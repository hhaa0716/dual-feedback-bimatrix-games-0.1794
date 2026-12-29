import Stitch.Cover
import Stitch.Axes

/-!
# Every leaf respects the breakpoints of the parameter formulas

Check the integer grid once, then propagate the inequalities through both
children of every split. The final statement uses the real knots in Axes.
-/
namespace Stitch.Cover

def aCuts : List ℕ := [12500000]
def thetaCuts : List ℕ :=
  [2200000, 4500000, 6500000, 8000000, 9000000, 10000000, 11500000,
   14000000, 17000000, 20000000, 25000000, 35000000, 46000000]
def bCuts : List ℕ := 18000000 :: thetaCuts

def good (cuts : List ℕ) (l h : ℕ) : Bool :=
  decide (lower ≤ l ∧ l ≤ h ∧ h ≤ upper ∧ ∀ c ∈ cuts, h ≤ c ∨ c ≤ l)

def Band.check {α : Type} (f : ℕ → ℕ → α → Bool) (lo : ℕ) : Band α → Bool
  | .last x => f lo upper x
  | .next x m tail => f lo m x && tail.check f m

def meshCheck (t : Band (Band (Band Plan))) : Bool :=
  t.check (fun a0 a1 bs => good aCuts a0 a1 &&
    bs.check (fun b0 b1 zs => good bCuts b0 b1 &&
      zs.check (fun z0 z1 _ => good [] z0 z1) lower) lower) lower

set_option maxHeartbeats 8000000 in
theorem mesh_checked : meshCheck mesh = true := by decide +kernel

#print axioms mesh_checked

private theorem good_left {cuts : List ℕ} {l h : ℕ} (hh : good cuts l h = true) :
    good cuts l (mid l h) = true := by
  rw [good, decide_eq_true_eq] at hh ⊢
  unfold mid
  obtain ⟨le, lh, hu, cross⟩ := hh
  refine ⟨le, by omega, by omega, fun n hn => ?_⟩
  have := cross n hn
  omega

private theorem good_right {cuts : List ℕ} {l h : ℕ} (hh : good cuts l h = true) :
    good cuts (mid l h) h = true := by
  rw [good, decide_eq_true_eq] at hh ⊢
  unfold mid
  obtain ⟨le, lh, hu, cross⟩ := hh
  refine ⟨by omega, by omega, hu, fun n hn => ?_⟩
  have := cross n hn
  omega

structure GoodBox (B : Box) : Prop where
  a : good aCuts B.a0 B.a1 = true
  b : good bCuts B.b0 B.b1 = true
  z : good [] B.z0 B.z1 = true

theorem Plan.all_good (p : Plan) {B : Box} (h : GoodBox B) :
    ∀ D ∈ p.expand B, GoodBox D := by
  induction p generalizing B with
  | leaf => simpa only [expand, List.forall_mem_singleton] using h
  | a l r il ir =>
    rw [expand, List.forall_mem_append]
    exact ⟨il ⟨good_left h.a, h.b, h.z⟩, ir ⟨good_right h.a, h.b, h.z⟩⟩
  | b l r il ir =>
    rw [expand, List.forall_mem_append]
    exact ⟨il ⟨h.a, good_left h.b, h.z⟩, ir ⟨h.a, good_right h.b, h.z⟩⟩
  | z l r il ir =>
    rw [expand, List.forall_mem_append]
    exact ⟨il ⟨h.a, h.b, good_left h.z⟩, ir ⟨h.a, h.b, good_right h.z⟩⟩

theorem Band.checked {α : Type} (t : Band α) {f : ℕ → ℕ → α → List Box}
    {P : Box → Prop} {lo : ℕ} {g : ℕ → ℕ → α → Bool} (hc : t.check g lo = true)
    (step : ∀ l r y, g l r y = true → ∀ B ∈ f l r y, P B) :
    ∀ B ∈ t.collect f lo, P B := by
  induction t generalizing lo with
  | last y => exact step _ _ _ hc
  | next y m tail ih =>
    rw [check, Bool.and_eq_true] at hc
    rw [collect, List.forall_mem_append]
    exact ⟨step _ _ _ hc.1, ih hc.2⟩

theorem forest_good (t : Band (Band (Band Plan))) (h : meshCheck t = true) :
    ∀ B ∈ forest t, GoodBox B := by
  unfold meshCheck at h
  unfold forest
  refine t.checked h ?_
  intro a0 a1 bs hb
  rw [Bool.and_eq_true] at hb
  refine bs.checked hb.2 ?_
  intro b0 b1 zs hz
  rw [Bool.and_eq_true] at hz
  refine zs.checked hz.2 ?_
  intro z0 z1 p hp
  exact p.all_good ⟨hb.1, hz.1, hp⟩

theorem Leaf.goodBox {B : Box} (h : Leaf B) : GoodBox B :=
  forest_good mesh mesh_checked _ h

#print axioms Leaf.goodBox

noncomputable section

structure Knots (B : Box) : Prop where
  loA : 218/1000 ≤ B.a₀
  hiA : B.a₁ ≤ 46/10
  ordA : B.a₀ ≤ B.a₁
  loB : 218/1000 ≤ B.b₀
  hiB : B.b₁ ≤ 46/10
  ordB : B.b₀ ≤ B.b₁
  loZ : 218/1000 ≤ B.z₀
  hiZ : B.z₁ ≤ 46/10
  ordZ : B.z₀ ≤ B.z₁
  fact : Axes.NoCross B.a₀ B.a₁ (125/100)
  cap : Axes.NoCross B.b₀ B.b₁ (18/10)
  theta : Axes.ThetaKnots B.b₀ B.b₁

theorem value_mono : Monotone value := fun _ _ h =>
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private theorem range_real {cuts : List ℕ} {l h : ℕ} (hh : good cuts l h = true) :
    218/1000 ≤ value l ∧ value h ≤ 46/10 ∧ value l ≤ value h := by
  rw [good, decide_eq_true_eq] at hh
  refine ⟨?_, ?_, value_mono hh.2.1⟩
  · exact le_trans (by norm_num [value, lower]) (value_mono hh.1)
  · exact le_trans (value_mono hh.2.2.1) (by norm_num [value, upper])

private theorem cross_real {cuts : List ℕ} {l h n : ℕ}
    (hh : good cuts l h = true) (hn : n ∈ cuts) :
    Axes.NoCross (value l) (value h) (value n) := by
  rw [good, decide_eq_true_eq] at hh
  exact (hh.2.2.2 n hn).imp (@value_mono _ _) (@value_mono _ _)

theorem Leaf.knots {B : Box} (h : Leaf B) : Knots B := by
  obtain ⟨ha, hb, hz⟩ := h.goodBox
  obtain ⟨la, ua, oa⟩ := range_real ha
  obtain ⟨lb, ub, ob⟩ := range_real hb
  obtain ⟨lz, uz, oz⟩ := range_real hz
  refine ⟨la, ua, oa, lb, ub, ob, lz, uz, oz, ?_, ?_, ?_⟩
  · rw [show (125/100:ℝ) = value 12500000 by norm_num [value]]
    exact cross_real ha List.mem_cons_self
  · rw [show (18/10:ℝ) = value 18000000 by norm_num [value]]
    exact cross_real hb List.mem_cons_self
  · have e : ([22/100, 45/100, 65/100, 80/100, 90/100, 100/100, 115/100,
        140/100, 170/100, 200/100, 250/100, 350/100, 460/100] : List ℝ) =
        thetaCuts.map value := by
      norm_num [thetaCuts, value]
    rw [Axes.ThetaKnots, e]
    intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
    exact cross_real hb (List.mem_cons_of_mem _ hk)

#print axioms Leaf.knots

end
end Stitch.Cover
