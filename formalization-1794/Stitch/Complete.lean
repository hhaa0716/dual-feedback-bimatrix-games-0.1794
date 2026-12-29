import Stitch.Verified
import Stitch.GridAtlas

/-! One can supply an accepted list of integer witnesses, or discharge
the premise via the separate native replay in Optional. -/
namespace Stitch.Complete
open Game

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A B : I → J → ℝ}

theorem game_of_verified (ok : IntCert.VerifiedCover) (hA : Box A) (hB : Box B) :
    ∃ p y, Nash A B p y :=
  Grid.game_1794 (Verified.static_1794 ok) hA hB

theorem game_of_chunks {parts : List (List ByteArray)}
    (ok : IntCert.verifyChunks parts = true) (hA : Box A) (hB : Box B) :
    ∃ p y, Nash A B p y :=
  game_of_verified (IntCert.verifiedCover_of_chunks ok) hA hB

theorem mixed {p : Game.Dist I} {y : Game.Dist J} (h : Nash A B p y) :
    (∀ u, pay A u y - pay A p y ≤ (897 : ℝ) / 5000) ∧
    (∀ v, pay B p v - pay B p y ≤ (897 : ℝ) / 5000) := by
  constructor
  · intro u
    exact (sub_le_sub (avg_upper u (le_best A y)) le_rfl).trans h.1
  · intro v
    rw [← pay_flip B p v, ← pay_flip B p y]
    exact (sub_le_sub (avg_upper v (le_best (flipM B) p)) le_rfl).trans h.2

theorem bound (ok : IntCert.VerifiedCover) (hA : Box A) (hB : Box B) :
    ∃ (p : Game.Dist I) (y : Game.Dist J),
    (∀ u, pay A u y - pay A p y ≤ (897 : ℝ) / 5000) ∧
    (∀ v, pay B p v - pay B p y ≤ (897 : ℝ) / 5000) := by
  obtain ⟨p, y, h⟩ := game_of_verified ok hA hB
  exact ⟨p, y, mixed h⟩

theorem lt_target : (897 : ℝ) / 5000 < 18 / 100 := by norm_num

#print axioms game_of_verified
#print axioms game_of_chunks
#print axioms bound
end Stitch.Complete
