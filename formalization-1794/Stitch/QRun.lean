import Stitch.QHistory
import Stitch.QLP
import Stitch.QPolicy
import Stitch.Complete

/-! Rational online trajectories, including every vertex query. -/
noncomputable section
namespace Stitch.Rational
open Grid Charts Application Interpolation

variable {I J L V W C : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Nonempty J] {vertex : L → Prediction.Label}
    {Δ : ℝ} {G : Atlas L V W C vertex Δ} {A B : I → J → ℝ}

structure QProgram (σ : Program G A B) : Prop where
  oracle : ∀ p, QProb p → QDist (σ.oracle p)
  select : ∀ p, (∀ l, QProb (p l)) → QProb (σ.select p).2

theorem rational_record {σ : Program G A B} (hg : QAtlas G) (hq : QProgram σ)
    {p : L → Prob I} (hp : ∀ l, QProb (p l)) : QRound (σ.next p) :=
  ⟨hg.cv _, hg.cw _, hq.select p hp, fun _ => q_reply₁ hg hp hq.oracle _,
    fun _ => q_reply₂ hg hp hq.oracle _⟩

theorem rational_run {σ : Program G A B} (hg : QAtlas G) (hq : QProgram σ)
    {T : ℕ} {s : Game.Dist I} (hs : QDist s) {H : Run L I T} (he : σ.Executes s H) :
    (∀ t, QRound (H.step t)) ∧ ∀ t l, QProb (prediction H.data t l) := by
  have ha : QDist H.anchor := by rw [he.1]; exact hs
  have hv : ∀ l i, Q (H.vertex l i) := by rw [he.2.1]; exact hg.label
  have hall (t : Fin T) : QRound (H.step t) := by
    induction t using WellFoundedLT.induction with
    | ind t ih =>
      rw [he.2.2 t]
      exact rational_record hg hq (prediction_rat H t ha hv ih)
  exact ⟨hall, fun t => prediction_rat H t ha hv (fun j _ => hall j)⟩

variable [Nonempty I]

theorem rational_hit {σ : Program G A B} (hg : QAtlas G) (hq : QProgram σ)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {p : L → Prob I} (hp : ∀ l, QProb (p l)) (hit : σ.Hit p) :
    ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  rcases hit with ⟨v,h⟩ | ⟨_,w,h⟩
  · exact q_repair_pass hA hB a b (q_mix _ _ (hg.base v) hp) h
  · exact q_repair_pass hA hB a b (q_mix _ _ (hg.first w) (q_row₁ hg hp hq.oracle)) h

/-- On the actual grid, rational choices exist. Every such choice yields
a rational run with a first passing query before the explicit deadline. -/
theorem execution (ok : IntCert.VerifiedCover)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {s : Game.Dist I} (qs : QDist s) (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    (∃ σ : Policy A B, QProgram σ) ∧
    ∀ σ : Policy A B, QProgram σ → ∃ H : Run BaseVertex I limit,
      σ.Executes s H ∧ (∀ t, QRound (H.step t)) ∧
      (∀ t l, QProb (prediction H.data t l)) ∧
      (∃ t, (∀ j, j < t → σ.AllDual (prediction H.data j)) ∧ σ.Hit (prediction H.data t)) ∧
      ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  constructor
  · obtain ⟨o,ho,hq⟩ := q_oracle a b
    obtain ⟨σ,he,hf⟩ := choose_program atlas_rat o ho hq
    exact ⟨σ, by rw [← he] at hq; exact ⟨hq,hf⟩⟩
  intro σ hq
  obtain ⟨H,he⟩ := σ.trajectory s limit
  have init := prepare (Game.finite_minimax _ _) hs hi hj
  obtain ⟨t,hprev,hit⟩ := σ.terminates (Verified.static_1794 ok) hA hB init mesh le_rfl he
  obtain ⟨hR,hP⟩ := rational_run atlas_rat hq qs he
  exact ⟨H,he,hR,hP,⟨t,hprev,hit⟩,rational_hit atlas_rat hq hA hB a b (hP t) hit⟩

theorem safe (ok : IntCert.VerifiedCover)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B)
    {s : Game.Dist I} (qs : QDist s) (hs : Game.Safe A s)
    (hi : ∀ i, Game.Fails A B (Game.point i))
    (hj : ∀ j, Game.Fails (Game.flipM B) (Game.flipM A) (Game.point j)) :
    ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  obtain ⟨⟨σ,hσ⟩,h⟩ := execution ok hA hB a b qs hs hi hj
  obtain ⟨_,_,_,_,_,hx⟩ := h σ hσ
  exact hx

theorem pure_exit (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B) :
    (∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y) ∨
      ∀ i, Game.Fails A B (Game.point i) := by
  by_cases h : ∀ i, Game.Fails A B (Game.point i)
  · exact Or.inr h
  unfold Game.Fails at h
  push Not at h
  obtain ⟨i,y,hy⟩ := h
  exact Or.inl (q_repair_pass hA hB a b (p := prob (Game.point i))
    (q_point i) ⟨y,(Game.fixed_iff _ _ _ _).mpr hy⟩)

theorem output (ok : IntCert.VerifiedCover)
    (hA : Game.Box A) (hB : Game.Box B) (a : QMat A) (b : QMat B) :
    ∃ x y, QDist x ∧ QDist y ∧ Game.Nash A B x y := by
  have a' : QMat (Game.flipM A) := fun j i => a i j
  have b' : QMat (Game.flipM B) := fun j i => b i j
  rcases q_safe_test hA hB a b with h | hs
  · exact h
  rcases pure_exit hA hB a b with h | hi
  · exact h
  rcases pure_exit (Game.box_flip hB) (Game.box_flip hA) b' a' with
    ⟨y,x,hy,hx,h₁,h₂⟩ | hj
  · exact ⟨x,y,hx,hy,h₂,h₁⟩
  rcases hs with ⟨s,qs,hs⟩ | ⟨s,qs,hs⟩
  · exact safe ok hA hB a b qs hs hi hj
  obtain ⟨y,x,hy,hx,h₁,h₂⟩ := safe ok (Game.box_flip hB) (Game.box_flip hA)
    b' a' qs hs hj hi
  exact ⟨x,y,hx,hy,h₂,h₁⟩

#print axioms rational_run
#print axioms execution
#print axioms output
end Stitch.Rational
end
