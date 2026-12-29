import Bit.Query
import Bit.Pick
import Stitch.GridExecution

/-! A common four-row matrix test for the two affine fixed-point equations.
Each potential cell uses the global LP responses at its three corners.
The selected cell and all three weights are returned by deterministic rules. -/
noncomputable section
namespace Stitch.Bit
open Charts Interpolation Application

private def axis (i : Fin 2) (v : Plane) := if i = 0 then v.1 else v.2

private def affineTest (u v : Fin 3 → Plane) (i : Fin 2 × Bool) (k : Fin 3) :=
  let δ := axis i.1 (u k) - axis i.1 (v k)
  if i.2 then Game.r + δ else Game.r - δ

private theorem test_iff (u v : Fin 3 → Plane) (y : Game.Dist (Fin 3)) :
    (∀ i, Game.avg y (affineTest u v i) ≤ Game.r) ↔ aff u y.w = aff v y.w := by
  have axis_iff (i : Fin 2) :
      (Game.avg y (affineTest u v (i,true)) ≤ Game.r ∧
       Game.avg y (affineTest u v (i,false)) ≤ Game.r) ↔
      Game.avg y (fun k => axis i (u k)) = Game.avg y (fun k => axis i (v k)) := by
    change (Game.avg y (fun k => Game.r + (axis i (u k) - axis i (v k))) ≤ Game.r ∧
      Game.avg y (fun k => Game.r - (axis i (u k) - axis i (v k))) ≤ Game.r) ↔ _
    simp only [Game.avg_add, Game.avg_const, Game.avg_sub]
    constructor
    · rintro ⟨a,b⟩
      linarith
    · intro h
      simp [h]
  have a : (∀ i, Game.avg y (affineTest u v i) ≤ Game.r) ↔
      ∀ i, Game.avg y (fun k => axis i (u k)) = Game.avg y (fun k => axis i (v k)) := by
    constructor
    · intro h i
      exact (axis_iff i).mp ⟨h _,h _⟩
    · rintro h ⟨i,b⟩
      cases b
      · exact ((axis_iff i).mpr (h i)).2
      · exact ((axis_iff i).mpr (h i)).1
  rw [a]
  constructor
  · intro h
    exact Prod.ext (h 0) (h 1)
  · intro h i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

private theorem solve_test (S : Solver) [Exact S] (u v : Fin 3 → Plane) :
    let y := S.solve (affineTest u v)
    (y.flag ≤ 0 → aff u y.col.w = aff v y.col.w) ∧
    ((∃ l : Prob (Fin 3), aff u l.w = aff v l.w) → y.flag ≤ 0) := by
  dsimp only
  rcases S.spec (affineTest u v) with ⟨hf,h⟩ | ⟨hf,h⟩
  · exact ⟨fun _ => (test_iff _ _ _).mp h, fun _ => hf.le⟩
  constructor
  · intro hn
    rw [hf] at hn
    norm_num at hn
  · rintro ⟨l,hl⟩
    have h' := (test_iff u v (asDist l)).mpr hl
    have hp := (Game.avg_strict (asDist l) h).trans_eq
      (Game.pay_cols (affineTest u v) (S.solve (affineTest u v)).row (asDist l))
    exact (hp.not_ge (Game.avg_upper _ h')).elim

variable {L V W C I J : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
    [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

private def valueAt (G : Atlas L V W C vertex Δ) (S : Solver)
    (A B : I → J → ℝ) (p : L → Prob I) (c : C) (k : Fin 3) :=
  G.values p (oracle S A B) ((G.piece c).second k)

private def cellReply (G : Atlas L V W C vertex Δ) (S : Solver)
    (A B : I → J → ℝ) (p : L → Prob I) (c : C) :=
  S.solve (affineTest (valueAt G S A B p c) ((G.piece c).corners vertex))

private def locate (G : Atlas L V W C vertex Δ) (S : Solver)
    (A B : I → J → ℝ) (p : L → Prob I) :=
  let c := pick (fun t => (cellReply G S A B p t).flag)
  (c,prob (cellReply G S A B p c).col)

private theorem locate_valid (G : Atlas L V W C vertex Δ) (S : Solver) [Exact S]
    (A B : I → J → ℝ) (p : L → Prob I) :
    let z := locate G S A B p
    (G.record p (oracle S A B) z.1 z.2).Valid vertex Δ := by
  let f c := (cellReply G S A B p c).flag
  have existsCell : ∃ c, f c ≤ 0 := by
    obtain ⟨⟨c,l⟩,h⟩ := Grid.select_cell G p (oracle S A B)
    refine ⟨c,(solve_test S (valueAt G S A B p c) ((G.piece c).corners vertex)).2 ⟨l,?_⟩⟩
    unfold valueAt
    rw [G.evaluation p (oracle S A B) c l, G.position p (oracle S A B) c l]
    exact Prod.ext h.fixA h.fixB
  let c := pick f
  let l := prob (cellReply G S A B p c).col
  have he : aff (valueAt G S A B p c) l.w = aff ((G.piece c).corners vertex) l.w :=
    (solve_test S (valueAt G S A B p c) ((G.piece c).corners vertex)).1 (pick_ok f existsCell)
  unfold valueAt at he
  rw [G.evaluation p (oracle S A B) c l, G.position p (oracle S A B) c l] at he
  exact ⟨G.diameter c,G.grid₁ c,G.grid₂ c,congrArg Prod.fst he,congrArg Prod.snd he⟩

def program (G : Atlas L V W C vertex Δ) (S : Solver) [Exact S] (A B : I → J → ℝ) :
    Grid.Program G A B where
  oracle := oracle S A B
  answer := oracle_spec S A B
  select := locate G S A B
  valid := locate_valid G S A B


theorem calc_select {G : Atlas L V W C vertex Δ}
    {X : Type} {M : Model X} [Exact M.S] {d : ℕ} {A B : X → I → J → ℝ} {p : X → L → Prob I}
    (hc : Fintype.card C ≤ M.n)
    (hval : ∀ w, Calc M d (fun x => (G.values (p x) (oracle M.S (A x) (B x)) w).1) ∧
                 Calc M d (fun x => (G.values (p x) (oracle M.S (A x) (B x)) w).2))
    (hcor : ∀ c k, Fits M.n (((G.piece c).corners vertex k).1) ∧
                   Fits M.n (((G.piece c).corners vertex k).2)) :
    (∀ k, Calc M (d+20) (fun x => ((program G M.S (A x) (B x)).select (p x)).2.w k)) ∧
    (∀ g : X → C → ℝ, (∀ c, Calc M d (fun x => g x c)) →
      Calc M (d+20) (fun x => g x ((program G M.S (A x) (B x)).select (p x)).1)) := by
  let F := fun c x => affineTest (valueAt G M.S (A x) (B x) (p x) c)
    ((G.piece c).corners vertex)
  have cost (c : C) : Mat M (d+2) (F c) := by
    rintro ⟨i,b⟩ k
    have hδ : Calc M (d+1) (fun x =>
        axis i (valueAt G M.S (A x) (B x) (p x) c k) - axis i ((G.piece c).corners vertex k)) := by
      unfold axis
      by_cases e : i = 0
      · simp only [if_pos e]
        exact (hval _).1.sub (literal (hcor c k).1)
      · simp only [if_neg e]
        exact (hval _).2.sub (literal (hcor c k).2)
    cases b
    · exact calc_r.sub hδ
    · exact calc_r.add hδ
  have hm : Fintype.card (Fin 2 × Bool) ≤ M.n := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    have := M.big
    omega
  have hn : Fintype.card (Fin 3) ≤ M.n := by
    rw [Fintype.card_fin]
    have := M.big
    omega
  let f := fun x c => (M.S.solve (F c x)).flag
  have hf (c : C) : Calc M (d+3) (fun x => f x c) :=
    Calc.lp hm hn (cost c) Reply.flag (Or.inl rfl)
  constructor
  · intro k
    let g := fun x c => (M.S.solve (F c x)).col.w k
    have hg (c : C) : Calc M (d+3) (fun x => g x c) :=
      Calc.lp hm hn (cost c) (fun y => y.col.w k) (Or.inr (Or.inr ⟨k,rfl⟩))
    exact (calc_pick (f := f) (g := g) hc hf hg).up (by omega)
  · intro g hg
    exact (calc_pick (f := f) (g := g) hc hf (fun c => (hg c).step.step.step)).up (by omega)

#print axioms program
#print axioms calc_select
end Stitch.Bit
end
