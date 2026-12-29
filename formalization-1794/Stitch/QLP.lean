import Stitch.QProject
import Stitch.Application

/-!
Rational versions of the safety test and the two LP alternatives.
The oracle answers every query. It can be chosen rational on rational
inputs, with arbitrary unused responses in the success case.
-/
namespace Stitch.Rational
open Interpolation Application

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem q_safe_test {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B)
    (a : QMat A) (b : QMat B) :
    (∃ p y, QDist p ∧ QDist y ∧ Game.Nash A B p y) ∨
    (∃ s, QDist s ∧ Game.Safe A s) ∨ (∃ s, QDist s ∧ Game.Safe (Game.flipM B) s) := by
  rcases q_minimax a with ⟨y,qy,hy⟩ | ⟨s,qs,hs⟩
  · have b' : QMat (Game.flipM B) := fun j i => b i j
    rcases q_minimax b' with ⟨p,qp,hp⟩ | ⟨t,qt,ht⟩
    · refine Or.inl ⟨p, y, qp, qy, ?_, ?_⟩
      · exact (sub_le_self _ (Game.pay_box hA p y).1).trans (hy (Game.br A y))
      · exact (sub_le_self _ (Game.pay_box (Game.box_flip hB) y p).1).trans
          (hp (Game.br (Game.flipM B) p))
    · exact Or.inr (Or.inr ⟨t, qt, Game.safe_of_dual _ _ ht⟩)
  · exact Or.inr (Or.inl ⟨s, qs, Game.safe_of_dual _ _ hs⟩)

omit [Nonempty I] in
theorem q_fixed_matrix {A B : I → J → ℝ} (a : QMat A) (b : QMat B)
    {p : Prob I} (hp : QProb p) : QMat (Game.D A B (asDist p)) := by
  intro k j
  have ha : Q (Game.avg (asDist p) (fun i => A i j)) :=
    q_sum (fun i => (hp i).mul (a i j))
  have hb (x : J) : Q (Game.avg (asDist p) (fun i => B i x)) :=
    q_sum (fun i => (hp i).mul (b i x))
  exact ((q_weight k.2).mul ((a k.1 j).sub ha)).add
    ((q_one.sub (q_weight k.2)).mul
      ((hb (Game.br (Game.flipM B) (asDist p))).sub (hb j)))

theorem q_pass {A B : I → J → ℝ} (a : QMat A) (b : QMat B)
    {p : Prob I} (hp : QProb p) (h : Passed A B p) :
    ∃ y : Game.Dist J, QDist y ∧
      Game.K (Game.reg A (asDist p) y) (Game.reg (Game.flipM B) y (asDist p)) ≤ Game.r := by
  rcases q_minimax (q_fixed_matrix a b hp) with ⟨y,qy,hy⟩ | ⟨π,_,hπ⟩
  · exact ⟨y, qy, (Game.fixed_iff _ _ _ _).mp hy⟩
  · exact (incompatible (π := π) hπ h).elim

theorem q_oracle {A B : I → J → ℝ} (a : QMat A) (b : QMat B) :
    ∃ o : Prob I → Game.Dist (I × Bool),
    (∀ p, Passed A B p ∨ Dual A B p (o p)) ∧ ∀ p, QProb p → QDist (o p) := by
  have test (p : Prob I) : ∃ π, (Passed A B p ∨ Dual A B p π) ∧ (QProb p → QDist π) := by
    by_cases hp : QProb p
    · rcases q_minimax (q_fixed_matrix a b hp) with ⟨y,_,hy⟩ | ⟨π,qπ,hπ⟩
      · exact ⟨Game.point (Classical.arbitrary I, false), Or.inl ⟨y,hy⟩,
          fun _ => q_point _⟩
      · exact ⟨π, Or.inr hπ, fun _ => qπ⟩
    · obtain ⟨o,ho⟩ := oracle_exists A B
      exact ⟨o p, ho p, fun h => (hp h).elim⟩
  exact ⟨fun p => (test p).choose, fun p => (test p).choose_spec.1,
    fun p => (test p).choose_spec.2⟩

#print axioms q_safe_test
#print axioms q_pass
#print axioms q_oracle

open Game

omit [Nonempty J] in
private theorem rational_regret {A : I → J → ℝ} (a : QMat A)
    {p : Game.Dist I} {y : Game.Dist J} (hp : QDist p) (hy : QDist y) :
    Q (reg A p y) := by
  have row (i : I) : Q (avg y (A i)) := q_sum fun j => (hy j).mul (a i j)
  exact (row (br A y)).sub (q_sum fun i => (hp i).mul (row i))

/-- The explicit repair uses one rational mixing coefficient. -/
private theorem repair_high_q {A B : I → J → ℝ} (a : QMat A) (hB : Box B)
    {p : Game.Dist I} {y : Game.Dist J} (hp : QDist p) (hy : QDist y)
    (hK : K (reg A p y) (reg (flipM B) y p) ≤ r) (hh : r < reg A p y) :
    ∃ p' : Game.Dist I, QDist p' ∧ reg A p' y = r ∧ reg (flipM B) y p' ≤ r := by
  let x := reg A p y
  let t := r / x
  have qt : Q t := q_r.div (rational_regret a hp hy)
  have hx : 0 < x := r_pos.trans hh
  have ht : 0 ≤ t := (div_pos r_pos hx).le
  have h1 : t ≤ 1 := (div_le_one hx).mpr hh.le
  have ht' : t * x = r := div_mul_cancel₀ _ hx.ne'
  have hk : R * x + r * reg (flipM B) y p ≤ r := by
    rw [K_forms] at hK
    exact (le_max_left _ _).trans hK
  refine ⟨Game.mix p (point (br A y)) t ht h1, ?_, ?_, (col_mix hB _ _ _ _ _ _).trans ?_⟩
  · intro i
    exact (qt.mul (hp i)).add ((q_one.sub qt).mul (q_point (br A y) i))
  · rw [reg, Game.pay, avg_mix, avg_point]
    unfold x reg Game.pay Game.best at ht'
    unfold Game.best
    linarith only [ht']
  · apply le_of_mul_le_mul_left _ hx
    unfold R at hk
    linarith only [hk, ht', congrArg (fun z => z * reg (flipM B) y p) ht']

theorem q_repair_pass {A B : I → J → ℝ} (hA : Game.Box A) (hB : Game.Box B)
    (a : QMat A) (b : QMat B) {p : Prob I} (hp : QProb p) (h : Passed A B p) :
    ∃ u e, QDist u ∧ QDist e ∧ Game.Nash A B u e := by
  obtain ⟨y,hy,hK⟩ := q_pass a b hp h
  have qp : QDist (asDist p) := hp
  rcases le_or_gt (reg A (asDist p) y) r with hx|hx
  · rcases le_or_gt (reg (flipM B) y (asDist p)) r with hz|hz
    · exact ⟨asDist p,y,qp,hy,hx,hz⟩
    · rw [K_symm] at hK
      have b' : QMat (flipM B) := fun j i => b i j
      obtain ⟨y',qy',heq,hle⟩ := repair_high_q b' (box_flip hA) hy qp hK hz
      exact ⟨asDist p,y',qp,qy',hle,heq.le⟩
  · obtain ⟨p',qp',heq,hle⟩ := repair_high_q a hB qp hy hK hx
    exact ⟨p',y,qp',hy,heq.le,hle⟩

#print axioms q_repair_pass
end Stitch.Rational
