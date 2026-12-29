import Fixed.Algorithm

noncomputable section
namespace Stitch.Fixed
open Bit (Model Mat Vec ProbVec calc_query calc_repair calc_choose)
open Interpolation Application Charts

variable {I J L V W C X : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype V]
    [Fintype W] [Fintype C] [Nonempty I] [Nonempty J] [Nonempty C]
    {vertex : L → Prediction.Label} {Δ : ℝ} {G : Atlas L V W C vertex Δ}
    {T N D : ℕ} {M : Model X} {A B : X → I → J → ℝ}

theorem calc_attempt (pd : ProbeDepth G T N D) (hn : N ≤ M.n)
    (hi : 2 * Fintype.card I ≤ M.n) (hj : Fintype.card J ≤ M.n)
    (ha : Mat M 0 A) (hb : Mat M 0 B) (i : Trial I V W T) :
    Vec M (D+50) (fun x => (attempt G T M.S (A x) (B x) i).1) ∧
    Vec M (D+50) (fun x => (attempt G T M.S (A x) (B x) i).2) := by
  let p := fun x => probe G T M.S (A x) (B x) i
  have h : ProbVec M D p := pd hn hi hj ha hb i
  have hq := (calc_query hi hj (ha.up (Nat.zero_le _)) (hb.up (Nat.zero_le _)) h).2.2
  have hp : Vec M D (fun x => asDist (p x)) := h
  exact calc_repair (by omega) hj (ha.up (Nat.zero_le _)) (hb.up (Nat.zero_le _))
    (hp.up (by omega)) hq

def fixedCount (V W : Type) [Fintype V] [Fintype W] (T : ℕ) :=
  1 + 2 * (T * (Fintype.card V + Fintype.card W))

theorem calc_run (pd : ProbeDepth G T N D)
    (hn : N + fixedCount V W T + 2 * (Fintype.card I + Fintype.card J) ≤ M.n)
    (ha : Mat M 0 A) (hb : Mat M 0 B) :
    Vec M (D+80) (fun x => (run G T M.S (A x) (B x)).1) ∧
    Vec M (D+80) (fun x => (run G T M.S (A x) (B x)).2) := by
  have hi : Fintype.card I ≤ M.n := by omega
  have hj : Fintype.card J ≤ M.n := by omega
  have hu : Fintype.card (Index I J V W T) ≤ M.n := by
    simp only [Index,Trial,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
    unfold fixedCount at hn
    omega
  have a' : Mat M 0 (fun x => Game.flipM (A x)) := fun j i => ha i j
  have b' : Mat M 0 (fun x => Game.flipM (B x)) := fun j i => hb i j
  refine calc_choose (g := fun x => pool G T M.S (A x) (B x)) (d := D+50)
    hi hj hu (ha.up (by omega)) (hb.up (by omega)) ?_
  rintro (_ | i | j)
  · exact ⟨(calc_anchor hj hi b').2.up (by omega), (calc_anchor hi hj ha).2.up (by omega)⟩
  · exact calc_attempt pd (by omega) (by omega) hj ha hb i
  · have h := calc_attempt pd (by omega) (by omega) hi b' a' j
    exact ⟨h.2,h.1⟩

#print axioms calc_run
end Stitch.Fixed
end


