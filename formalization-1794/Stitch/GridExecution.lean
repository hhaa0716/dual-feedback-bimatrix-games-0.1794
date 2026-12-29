import Stitch.GridAtlas

/-! # Execution of all vertex queries on the three explicit grids -/
noncomputable section
namespace Stitch.Grid
open Interpolation Application Charts Prediction

abbrev BaseVertex := Vertex count
abbrev FirstVertex := Vertex (count*factor)
abbrev SecondVertex := Vertex (count*factor*factor)
abbrev FineCell := Cell (count*factor*factor)

def limit := Selection.horizon (Endgame.depth Endgame.base Endgame.windows)
  (Fintype.card BaseVertex)


variable {L V W C I J : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
  [Fintype I] [Fintype J] {T : ℕ} {vertex : L → Label} {Δ : ℝ}

/-- A causal update has a solution on a finite interval. Starting with
arbitrary placeholders and updating in parallel, every iteration fixes
at least the next entry of the prefix. -/
theorem causal {X : Type} (seed : X) (F : (Fin T → X) → Fin T → X)
    (hp : ∀ f g t, (∀ j, j < t → f j = g j) → F f t = F g t) :
    ∃ f, ∀ t, f t = F f t := by
  let iter : ℕ → Fin T → X := Nat.rec (motive := fun _ => Fin T → X)
    (fun _ => seed) (fun _ => F)
  have h (n : ℕ) : ∀ t : Fin T, t.val < n → iter n t = F (iter n) t := by
    induction n with
    | zero => exact fun t ht => (Nat.not_lt_zero t.val ht).elim
    | succ n ih =>
      intro t ht
      change F (iter n) t = F (F (iter n)) t
      exact hp _ _ _ (fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ ht)))
  exact ⟨iter T, fun t => h T t t.isLt⟩

/-- Select an actual cell, retaining the cell index and local
coordinates so that *all* the globally shared LP records can be used. -/
theorem select_cell (G : Atlas L V W C vertex Δ) (p : L → Prob I)
    (oracle : Prob I → Game.Dist (I × Bool)) :
    ∃ z : C × Prob (Fin 3), (G.record p oracle z.1 z.2).Valid vertex Δ := by
  obtain ⟨F,hF,hpiece⟩ := G.glue (G.values p oracle)
  have hm : Set.MapsTo F domain domain := by
    intro x hx
    obtain ⟨c,l,rfl⟩ := G.cover x hx
    rw [hpiece c l hx]
    exact ⟨mean_bounds l (f := fun k => (G.values p oracle ((G.piece c).second k)).1)
        (fun k => (G.value_mem p oracle ((G.piece c).second k)).1),
      mean_bounds l (f := fun k => (G.values p oracle ((G.piece c).second k)).2)
        (fun k => (G.value_mem p oracle ((G.piece c).second k)).2)⟩
  have hq : Game.q ≤ Game.L := by norm_num [Game.q, Game.L, Game.R, Game.r]
  obtain ⟨x,hx,hfix⟩ := Brouwer.square hq hF hm
  obtain ⟨c,l,rfl⟩ := G.cover x hx
  rw [hpiece c l hx, G.evaluation p oracle c l, G.position p oracle c l] at hfix
  exact ⟨(c,l), G.diameter c, G.grid₁ c, G.grid₂ c,
    congrArg Prod.fst hfix, congrArg Prod.snd hfix⟩

variable [Nonempty J] {A B : I → J → ℝ} {G : Atlas L V W C vertex Δ}

/-- A fixed choice of dual LP answers and triangle tie-breaking. An
arbitrary dummy answer on a successful query permits completion of
the histories after the first exit. -/
structure Program (G : Atlas L V W C vertex Δ) (A B : I → J → ℝ) where
  oracle : Prob I → Game.Dist (I × Bool)
  answer : ∀ p, Passed A B p ∨ Dual A B p (oracle p)
  select : (L → Prob I) → C × Prob (Fin 3)
  valid : ∀ p, (G.record p oracle (select p).1 (select p).2).Valid vertex Δ

namespace Program

theorem exists_program [Nonempty I] (G : Atlas L V W C vertex Δ) (A B : I → J → ℝ) :
    Nonempty (Program G A B) := by
  obtain ⟨o,ho⟩ := oracle_exists A B
  exact ⟨⟨o,ho,fun p => (select_cell G p o).choose,
    fun p => (select_cell G p o).choose_spec⟩⟩

variable (σ : Program G A B)

def next (p : L → Prob I) := G.record p σ.oracle (σ.select p).1 (σ.select p).2

def Executes (s : Game.Dist I) (H : Run L I T) : Prop :=
  H.anchor = s ∧ H.vertex = vertex ∧ ∀ t, H.step t = σ.next (prediction H.data t)

omit [Fintype C] in
/-- Each choice is evaluated on the pre-update predictions of the
same histories. This is an existence theorem for real strategies. -/
theorem trajectory (s : Game.Dist I) (T : ℕ) :
    ∃ H : Run L I T, σ.Executes s H := by
  let R (f : Fin T → Round L I) : Run L I T := ⟨s,vertex,f⟩
  let F (f : Fin T → Round L I) (t : Fin T) := σ.next (prediction (R f).data t)
  have hp (f g : Fin T → Round L I) (t : Fin T) (h : ∀ j, j < t → f j = g j) :
      F f t = F g t := congrArg σ.next
    (Run.prediction_prefix (H := R f) (F := R g) rfl rfl h)
  obtain ⟨f,hf⟩ := causal (σ.next (fun _ => prob s)) F hp
  exact ⟨R f,rfl,rfl,hf⟩


/-- All first-level vertices, not just the selected three. -/
def FirstDual (p : L → Prob I) : Prop :=
  ∀ v, Dual A B (mix (G.toBase v) p) (G.reply₁ p σ.oracle v)

/-- No exit in either of the two complete grids of queries. -/
def AllDual (p : L → Prob I) : Prop :=
  σ.FirstDual p ∧
  ∀ w, Dual A B (mix (G.toFirst w) (G.row₁ p σ.oracle)) (G.reply₂ p σ.oracle w)

/-- A second-level success requires a complete failed first level. -/
def Hit (p : L → Prob I) : Prop :=
  (∃ v, Passed A B (mix (G.toBase v) p)) ∨
    (σ.FirstDual p ∧ ∃ w, Passed A B (mix (G.toFirst w) (G.row₁ p σ.oracle)))

omit [Fintype C]

theorem outcome (p : L → Prob I) : σ.Hit p ∨ σ.AllDual p := by
  by_cases hv : ∃ v, Passed A B (mix (G.toBase v) p)
  · exact Or.inl (Or.inl hv)
  have h₁ : σ.FirstDual p := fun v =>
    (σ.answer _).resolve_left (fun h => hv ⟨v,h⟩)
  by_cases hw : ∃ w, Passed A B (mix (G.toFirst w) (G.row₁ p σ.oracle))
  · exact Or.inl (Or.inr ⟨h₁,hw⟩)
  exact Or.inr ⟨h₁, fun w => (σ.answer _).resolve_left (fun h => hw ⟨w,h⟩)⟩

theorem failedAt {H : Run L I T} {t : Fin T}
    (he : H.step t = σ.next (prediction H.data t))
    (h : σ.AllDual (prediction H.data t)) : H.FailedAt A B t := by
  let p := prediction H.data t
  let c := (σ.select p).1
  constructor
  · intro k
    have hv := h.1 ((G.piece c).first k)
    rw [G.first, push_mix] at hv
    unfold Run.firstInput Run.p
    rw [he]
    exact hv
  · intro k
    have hw := h.2 ((G.piece c).second k)
    rw [G.second, push_mix] at hw
    unfold Run.secondInput
    rw [he]
    exact hw

variable [Nonempty I]

theorem repaired (hA : Game.Box A) (hB : Game.Box B) {p : L → Prob I}
    (h : σ.Hit p) : ∃ u e, Game.Nash A B u e := by
  rcases h with ⟨_,h⟩ | ⟨_,_,h⟩ <;> exact repair_pass hA hB h

/-- For any complete history following the recorded choices, there
is a first successful round among the globally enumerated vertices. -/
theorem terminates (cert : Endgame.StaticHyp Endgame.windows)
    (hA : Game.Box A) (hB : Game.Box B) {s : Game.Dist I} (hi : Prepared A B s)
    (hΔ : Mesh Δ) (hT : Selection.horizon (Endgame.depth Endgame.base Endgame.windows)
      (Fintype.card L) ≤ T) {H : Run L I T} (he : σ.Executes s H) :
    ∃ t, (∀ j, j < t → σ.AllDual (prediction H.data j)) ∧ σ.Hit (prediction H.data t) := by
  classical
  obtain ⟨ha,hv,hs⟩ := he
  have hc (t : Fin T) : (H.step t).Valid H.vertex Δ := by
    rw [hs t,hv]
    exact σ.valid _
  have hn : ¬ ∀ t, σ.AllDual (prediction H.data t) := by
    intro h
    exact no_failed_trace cert H hT hA hB (ha.symm ▸ hi) hΔ hc
      (fun t => σ.failedAt (hs t) (h t))
  let S := Finset.univ.filter fun t => ¬ σ.AllDual (prediction H.data t)
  have hne : S.Nonempty := by
    obtain ⟨t,ht⟩ := not_forall.mp hn
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image S id hne
  refine ⟨t, ?_, (σ.outcome _).resolve_right (Finset.mem_filter.mp ht).2⟩
  intro j hj
  by_contra h
  exact hj.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

end Program

abbrev Policy (A B : I → J → ℝ) := Program (atlas count_pos) A B

/-- From a safe anchor after the initial tests, every valid
deterministic LP and fixed-point selection has an execution. All
queries in earlier rounds fail, a vertex passes within the explicit
horizon, and this successful LP admits the standard regret repair. -/
theorem execution_1794 (cert : Endgame.StaticHyp Endgame.windows)
    [Nonempty I] (hA : Game.Box A) (hB : Game.Box B) (s : Game.Dist I)
    (hs : Game.Safe A s) (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    Nonempty (Policy A B) ∧ ∀ σ : Policy A B, ∃ H : Run BaseVertex I limit,
      σ.Executes s H ∧
      (∃ t, (∀ j, j < t → σ.AllDual (prediction H.data j)) ∧ σ.Hit (prediction H.data t)) ∧
      ∃ p y, Game.Nash A B p y := by
  refine ⟨Program.exists_program _ _ _, fun σ => ?_⟩
  obtain ⟨H,hH⟩ := σ.trajectory s limit
  have init := prepare (Game.finite_minimax _ _) hs hi hj
  obtain ⟨t,ht,hpass⟩ := σ.terminates cert hA hB init mesh le_rfl hH
  exact ⟨H,hH,⟨t,ht,hpass⟩,σ.repaired hA hB hpass⟩

#print axioms causal
#print axioms select_cell
#print axioms Program.trajectory
#print axioms Program.terminates
#print axioms execution_1794

end Stitch.Grid
end

