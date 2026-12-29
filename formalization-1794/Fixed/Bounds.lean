import Fixed.Reliable

noncomputable section
namespace Stitch.Fixed
open Bit Game Interpolation Application

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A B : I → J → ℝ}

omit [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] in
theorem box (h : Box A) (i j) : -1 ≤ A i j ∧ A i j ≤ 1 :=
  ⟨le_trans (by norm_num) (h i j).1,(h i j).2⟩

omit [Nonempty I] in
theorem bounded (hA : Box A) (hB : Box B) (p : Game.Dist I) (k : I × Bool) (j : J) :
    -1 ≤ D A B p k j ∧ D A B p k j ≤ 1 := by
  have ha : 0 ≤ avg p (fun i => A i j) := avg_lower _ (fun i => (hA i j).1)
  have ha' : avg p (fun i => A i j) ≤ 1 := avg_upper _ (fun i => (hA i j).2)
  have hb : 0 ≤ avg p (fun i => B i j) := avg_lower _ (fun i => (hB i j).1)
  have hb' : avg p (fun i => B i j) ≤ 1 := avg_upper _ (fun i => (hB i j).2)
  have ha0 := (hA k.1 j).1
  have ha1 := (hA k.1 j).2
  have h0 : 0 ≤ Game.best (flipM B) p :=
    avg_lower _ (fun i => (hB i (br (flipM B) p)).1)
  have h1 : Game.best (flipM B) p ≤ 1 :=
    avg_upper _ (fun i => (hB i (br (flipM B) p)).2)
  unfold D
  cases k.2 <;> norm_num [Game.weight,Game.R,Game.r] <;> constructor <;> linarith

variable (S : Solver) [Reliable S]

theorem success (hA : Box A) (hB : Box B) (p : Prob I)
    (h : (query S A B p).flag ≤ 0) :
    ∀ k, Game.avg (query S A B p).col (Game.D A B (asDist p) k) ≤ Game.r := by
  rcases Reliable.spec (S := S) _ (bounded hA hB (asDist p)) with ⟨_,hc⟩ | ⟨hf,_⟩
  · exact hc
  · unfold query at h
    rw [hf] at h
    norm_num at h

theorem miss (hA : Box A) (hB : Box B) (p : Prob I)
    (h : ¬ (query S A B p).flag ≤ 0) : Weak.Dual A B p (oracle S A B p) := by
  rcases Reliable.spec (S := S) _ (bounded hA hB (asDist p)) with ⟨hf,_⟩ | ⟨_,hc⟩
  · exact (h hf.le).elim
  · exact hc

end Stitch.Fixed
end
