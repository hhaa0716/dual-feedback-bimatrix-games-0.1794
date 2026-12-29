import Fixed.Cell
import Bit.Width
import Stitch.QPolicy

/-!
# One feedback round using global oracle replies and local Cramer formulas

The table of mesh and interpolation constants depends only on the
atlas. Both layers of vertex queries are computed before selecting the
cell. The chosen cell is allowed to vary with the input game.
-/
noncomputable section
namespace Stitch.Fixed
open Bit Interpolation Application Charts

variable {L V W C : Type} [Fintype L] [Fintype V] [Fintype W] [Fintype C]
    {vertex : L → Prediction.Label} {Δ : ℝ}

private theorem constants {K : Type} [Fintype K] (f : K → ℝ) (h : ∀ k, Rational.Q (f k)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k, Fits n (f k) := by
  choose w hw using fun k => fits_rat (h k)
  exact ⟨Finset.univ.sup w,fun _ hn k =>
    (hw k).up ((Finset.le_sup (f := w) (Finset.mem_univ k)).trans hn)⟩

private structure Tables (G : Atlas L V W C vertex Δ) (n : ℕ) : Prop where
  labels : Fintype.card L ≤ n
  first : Fintype.card V ≤ n
  second : Fintype.card W ≤ n
  cells : Fintype.card C ≤ n
  base : ∀ v k, Fits n ((G.toBase v).w k)
  next : ∀ w v, Fits n ((G.toFirst w).w v)
  cv : ∀ c i k, Fits n (((G.piece c).cv i).w k)
  cw : ∀ c i k, Fits n (((G.piece c).cw i).w k)
  corners : ∀ c k, Fits n (((G.piece c).corners vertex k).1) ∧
    Fits n (((G.piece c).corners vertex k).2)

private theorem tables (G : Atlas L V W C vertex Δ) (hg : Rational.QAtlas G) :
    ∃ N : ℕ, ∀ n ≥ N, Tables G n := by
  obtain ⟨a,ha⟩ := constants (fun i : V × L => (G.toBase i.1).w i.2)
    (fun i => hg.base i.1 i.2)
  obtain ⟨b,hb⟩ := constants (fun i : W × V => (G.toFirst i.1).w i.2)
    (fun i => hg.first i.1 i.2)
  obtain ⟨u,hu⟩ := constants (fun i : C × Fin 3 × Fin 3 => ((G.piece i.1).cv i.2.1).w i.2.2)
    (fun i => hg.cv i.1 i.2.1 i.2.2)
  obtain ⟨v,hv⟩ := constants (fun i : C × Fin 3 × Fin 3 => ((G.piece i.1).cw i.2.1).w i.2.2)
    (fun i => hg.cw i.1 i.2.1 i.2.2)
  obtain ⟨r,hr⟩ := constants (fun i : C × Fin 3 => ((G.piece i.1).corners vertex i.2).1)
    (fun i => (Rational.q_corners hg i.1 i.2).1)
  obtain ⟨s,hs⟩ := constants (fun i : C × Fin 3 => ((G.piece i.1).corners vertex i.2).2)
    (fun i => (Rational.q_corners hg i.1 i.2).2)
  refine ⟨Fintype.card L + Fintype.card V + Fintype.card W + Fintype.card C +
    a + b + u + v + r + s, fun n hn => ?_⟩
  exact ⟨by omega, by omega, by omega, by omega,
    fun j k => ha n (by omega) (j,k), fun j k => hb n (by omega) (j,k),
    fun c i k => hu n (by omega) (c,i,k), fun c i k => hv n (by omega) (c,i,k),
    fun c k => ⟨hr n (by omega) (c,k),hs n (by omega) (c,k)⟩⟩

private theorem point_calc {X : Type} {M : Model X} {d : ℕ} (l i : L) :
    Calc M d (fun _ => (Game.point l).w i) := by
  classical
  unfold Game.point
  dsimp
  split
  · exact one
  · exact zero

variable [Nonempty C]

theorem round_depth (G : Atlas L V W C vertex Δ) (hg : Rational.QAtlas G) :
    ∃ N : ℕ, ∀ {X I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      {M : Model X} {d : ℕ} {A B : X → I → J → ℝ} {p : X → L → Prob I},
      N ≤ M.n → 2*Fintype.card I ≤ M.n → Fintype.card J ≤ M.n →
      Mat M d A → Mat M d B → (∀ l, ProbVec M d (fun x => p x l)) →
      (let r := fun x => (program G M.S (A x) (B x)).next (p x)
       (ProbVec M (d+200) (fun x => (r x).globalWeights) ∧
        ProbVec M (d+200) (fun x => (r x).u) ∧
        ProbVec M (d+200) (fun x => (r x).v)) ∧
       (∀ v, ProbVec M (d+200) (fun x => mix (G.toBase v) (p x))) ∧
       (∀ w, ProbVec M (d+200) (fun x =>
          mix (G.toFirst w) (G.row₁ (p x) (oracle M.S (A x) (B x)))))) := by
  obtain ⟨N,hN⟩ := tables G hg
  refine ⟨N,?_⟩
  intro X I J _ _ _ _ M d A B p h hi hj a b hp
  have tab := hN M.n h
  have h3 : Fintype.card (Fin 3) ≤ M.n := by rw [Fintype.card_fin]; have := M.big; omega
  let o := fun x => oracle M.S (A x) (B x)
  have t₁ (v : V) : ProbVec M (d+2) (fun x => mix (G.toBase v) (p x)) :=
    calc_mix (w := fun _ => G.toBase v) (u := p) tab.labels
      (fun l => literal (tab.base v l)) hp
  have r₁ (v : V) : Vec M (d+12) (fun x => G.reply₁ (p x) (o x) v) :=
    (calc_query (d := d+2) (A := A) (B := B) (p := fun x => mix (G.toBase v) (p x)) hi hj
      (fun i j => (a i j).step.step) (fun i j => (b i j).step.step) (t₁ v)).2.1
  have n₁ (v : V) := calc_normalize (π := fun x => G.reply₁ (p x) (o x) v) hi (r₁ v)
  have t₂ (w : W) : ProbVec M (d+19) (fun x =>
      mix (G.toFirst w) (G.row₁ (p x) (o x))) :=
    calc_mix (w := fun _ => G.toFirst w) (u := fun x => G.row₁ (p x) (o x))
      tab.first (fun v => literal (tab.next w v)) (fun v => (n₁ v).1)
  have r₂ (w : W) : Vec M (d+29) (fun x => G.reply₂ (p x) (o x) w) :=
    (calc_query (d := d+19) (A := A) (B := B)
      (p := fun x => mix (G.toFirst w) (G.row₁ (p x) (o x))) hi hj
      (fun i j => (a i j).up (by omega)) (fun i j => (b i j).up (by omega)) (t₂ w)).2.1
  have n₂ (w : W) := calc_normalize (π := fun x => G.reply₂ (p x) (o x) w) hi (r₂ w)
  have hv (w : W) : Calc M (d+34) (fun x => (G.values (p x) (o x) w).1) ∧
      Calc M (d+34) (fun x => (G.values (p x) (o x) w).2) := by
    have hf : Calc M (d+19) (fun x => (G.values (p x) (o x) w).1) :=
      Calc.sum (f := fun x v => (G.toFirst w).w v * Game.slope (G.reply₁ (p x) (o x) v))
        tab.first (fun v => (literal (tab.next w v)).mul (n₁ v).2)
    exact ⟨hf.up (by omega), (n₂ w).2⟩
  obtain ⟨hl,hs⟩ := calc_select (d := d+34) (G := G) (A := A) (B := B) (p := p)
    tab.cells hv tab.corners
  let r := fun x => (program G M.S (A x) (B x)).next (p x)
  have hl₂ : ProbVec M (d+114) (fun x => (r x).l₂) := hl
  have hl₁ : ProbVec M (d+116) (fun x => (r x).l₁) :=
    calc_mix (w := fun x => (r x).l₂) (u := fun x => (r x).cw) h3 hl₂
      (fun i k => hs (fun _ c => ((G.piece c).cw i).w k) (fun c => literal (tab.cw c i k)))
  have hl₀ : ProbVec M (d+118) (fun x => (r x).l₀) :=
    calc_mix (w := fun x => (r x).l₁) (u := fun x => (r x).cv) h3 hl₁
      (fun i k => (hs (fun _ c => ((G.piece c).cv i).w k)
        (fun c => literal (tab.cv c i k))).step.step)
  have hw : ProbVec M (d+120) (fun x => (r x).globalWeights) :=
    calc_mix (w := fun x => (r x).l₀)
      (u := fun x k => prob (Game.point ((r x).label k))) h3 hl₀
      (fun k l => (hs (fun _ c => (Game.point ((G.piece c).label k)).w l)
        (fun c => point_calc _ _)).up (by omega))
  have hu : ProbVec M (d+118) (fun x => (r x).u) :=
    calc_mix (w := fun x => (r x).l₁) (u := fun x => (r x).u₁) h3 hl₁
      (fun k i => (hs (fun x c => (G.row₁ (p x) (o x) ((G.piece c).first k)).w i)
        (fun c => ((n₁ ((G.piece c).first k)).1 i).up (by omega))).step.step)
  have hv' : ProbVec M (d+116) (fun x => (r x).v) :=
    calc_mix (w := fun x => (r x).l₂) (u := fun x => (r x).u₂) h3 hl₂
      (fun k i => hs (fun x c =>
        (Game.normalize (G.reply₂ (p x) (o x) ((G.piece c).second k))).w i)
        (fun c => (n₂ ((G.piece c).second k)).1 i))
  exact ⟨⟨fun l => (hw l).up (by omega), fun i => (hu i).up (by omega),
      fun i => (hv' i).up (by omega)⟩,
    fun v i => (t₁ v i).up (by omega), fun w i => (t₂ w i).up (by omega)⟩

#print axioms round_depth
end Stitch.Fixed
end
