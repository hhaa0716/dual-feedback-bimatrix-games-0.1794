import Fixed.Threshold

/-! Consequences of the relaxed threshold on pure row and security queries. -/
namespace Stitch.Weak

variable {I J : Type} [Fintype I] [Fintype J] {A B : I → J → ℝ}

theorem safe {s : Game.Dist I} (hs : ∀ j, r < Game.avg s (fun i => A i j))
    (e : Game.Dist J) : r ≤ Game.pay A s e :=
  ((Game.avg_strict e hs).trans_eq (Game.pay_cols _ _ _)).le

variable [Nonempty J]

private theorem cell_upper (hA : Game.Box A) (hB : Game.Box B)
    (i : I) (j : J) (k : I × Bool) :
    Game.D A B (Game.point i) k j ≤ Game.R * (2 - A i j - B i j) := by
  obtain ⟨hw₁,hw₂⟩ := Game.weight_range k.2
  have h₁ : 0 ≤ Game.weight k.2 := Game.r_pos.le.trans hw₁
  have h₂ : 0 ≤ 1 - Game.weight k.2 := by
    have := Game.r_pos
    unfold Game.R at hw₂
    linarith
  have h₃ : 1 - Game.weight k.2 ≤ Game.R := sub_le_sub_left hw₁ _
  unfold Game.D
  rw [Game.avg_point, Game.avg_point]
  have hx := mul_le_mul_of_nonneg_right hw₂ (sub_nonneg.mpr (hA i j).2)
  have hy := mul_le_mul_of_nonneg_right h₃ (sub_nonneg.mpr (hB i j).2)
  have ha := mul_le_mul_of_nonneg_left
    (sub_le_sub (hA k.1 j).2 (le_refl (A i j))) h₁
  have hb := mul_le_mul_of_nonneg_left
    (sub_le_sub (Game.best_le (Game.box_flip hB) (Game.point i)) (le_refl (B i j))) h₂
  linarith only [ha,hb,hx,hy]

theorem mixed_cap (hA : Game.Box A) (hB : Game.Box B)
    (hi : ∀ i, ∃ π, Dual A B (Application.prob (Game.point i)) π)
    (p : Game.Dist I) (e : Game.Dist J) :
    Game.pay A p e + Game.pay B p e ≤ 2 - Game.q + 1/10^23 := by
  unfold Game.pay
  rw [← Game.avg_add]
  apply Game.avg_upper
  intro i
  obtain ⟨π,hπ⟩ := hi i
  rw [← Game.avg_add]
  apply Game.avg_upper
  intro j
  have h : r < Game.R * (2 - A i j - B i j) :=
    (hπ j).trans_le (Game.avg_upper π (cell_upper hA hB i j))
  norm_num [r,Game.q,Game.R,Game.r] at h ⊢
  linarith only [h]

#print axioms mixed_cap
#print axioms safe
end Stitch.Weak
