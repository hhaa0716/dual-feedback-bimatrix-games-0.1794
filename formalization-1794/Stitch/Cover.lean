import Stitch.CoverList
import Stitch.Static

/-!
# Coverage by the actual bisection forest

`CoverList` records the grid of `mesh.txt` and the two ordered children of
every split, sharing identical subtrees. All coordinates are integer multiples
of 10⁻⁷. Its executable `leaves` traverses A, b, z, then low child before high
child. No file, external verifier or floating-point split rule enters the proof.

The count is computed on the shared tree, avoiding reduction of a 78188-element
list in the kernel. Coverage uses closed intervals, including every cut point.
-/
namespace Stitch.Cover

def Plan.count : Plan → ℕ
  | .leaf => 1
  | .a l h => l.count + h.count
  | .b l h => l.count + h.count
  | .z l h => l.count + h.count

def Band.total {α : Type} (w : α → ℕ) : Band α → ℕ
  | .last x => w x
  | .next x _ tail => w x + tail.total w

theorem Plan.length_expand (p : Plan) (B : Box) : (p.expand B).length = p.count := by
  induction p generalizing B <;> simp_all only [expand, count, List.length_singleton, List.length_append]

theorem Band.length_collect {α : Type} (t : Band α) (lo : ℕ) (f : ℕ → ℕ → α → List Box)
    (w : α → ℕ) (h : ∀ l r x, (f l r x).length = w x) :
    (t.collect f lo).length = t.total w := by
  induction t generalizing lo with
  | last x => exact h _ _ _
  | next x m tail ih => rw [collect, total, List.length_append, h, ih]

theorem forest_length (t : Band (Band (Band Plan))) :
    (forest t).length = t.total (Band.total (Band.total Plan.count)) := by
  unfold forest
  apply Band.length_collect
  intro a0 a1 bs
  apply Band.length_collect
  intro b0 b1 zs
  apply Band.length_collect
  intro z0 z1 p
  exact p.length_expand _

set_option maxHeartbeats 4000000 in
theorem leaves_length : leaves.length = 78188 := by
  rw [leaves, forest_length]
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem roots_count : mesh.total (Band.total (Band.total (fun _ => 1))) = 33320 := by
  decide +kernel

#print axioms leaves_length
#print axioms roots_count

noncomputable section

def value (n : ℕ) : ℝ := (n:ℝ) / 10000000

def Box.a₀ (B : Box) := value B.a0
def Box.a₁ (B : Box) := value B.a1
def Box.b₀ (B : Box) := value B.b0
def Box.b₁ (B : Box) := value B.b1
def Box.z₀ (B : Box) := value B.z0
def Box.z₁ (B : Box) := value B.z1

structure Contains (B : Box) (a b z : ℝ) : Prop where
  loA : B.a₀ ≤ a
  hiA : a ≤ B.a₁
  loB : B.b₀ ≤ b
  hiB : b ≤ B.b₁
  loZ : B.z₀ ≤ z
  hiZ : z ≤ B.z₁

theorem Plan.covers (p : Plan) {B : Box} {a b z : ℝ} (h : Contains B a b z) :
    ∃ D ∈ p.expand B, Contains D a b z := by
  induction p generalizing B with
  | leaf => exact ⟨B, by simp [expand], h⟩
  | a l r il ir =>
    rw [expand]
    rcases le_total a (value (mid B.a0 B.a1)) with ha | ha
    · obtain ⟨D, hd, hx⟩ := il (B := {B with a1 := mid B.a0 B.a1})
        ⟨h.loA, ha, h.loB, h.hiB, h.loZ, h.hiZ⟩
      exact ⟨D, List.mem_append_left _ hd, hx⟩
    · obtain ⟨D, hd, hx⟩ := ir (B := {B with a0 := mid B.a0 B.a1})
        ⟨ha, h.hiA, h.loB, h.hiB, h.loZ, h.hiZ⟩
      exact ⟨D, List.mem_append_right _ hd, hx⟩
  | b l r il ir =>
    rw [expand]
    rcases le_total b (value (mid B.b0 B.b1)) with hb | hb
    · obtain ⟨D, hd, hx⟩ := il (B := {B with b1 := mid B.b0 B.b1})
        ⟨h.loA, h.hiA, h.loB, hb, h.loZ, h.hiZ⟩
      exact ⟨D, List.mem_append_left _ hd, hx⟩
    · obtain ⟨D, hd, hx⟩ := ir (B := {B with b0 := mid B.b0 B.b1})
        ⟨h.loA, h.hiA, hb, h.hiB, h.loZ, h.hiZ⟩
      exact ⟨D, List.mem_append_right _ hd, hx⟩
  | z l r il ir =>
    rw [expand]
    rcases le_total z (value (mid B.z0 B.z1)) with hz | hz
    · obtain ⟨D, hd, hx⟩ := il (B := {B with z1 := mid B.z0 B.z1})
        ⟨h.loA, h.hiA, h.loB, h.hiB, h.loZ, hz⟩
      exact ⟨D, List.mem_append_left _ hd, hx⟩
    · obtain ⟨D, hd, hx⟩ := ir (B := {B with z0 := mid B.z0 B.z1})
        ⟨h.loA, h.hiA, h.loB, h.hiB, hz, h.hiZ⟩
      exact ⟨D, List.mem_append_right _ hd, hx⟩

theorem Band.covers {α : Type} (t : Band α) {f : ℕ → ℕ → α → List Box}
    {P : Box → Prop} {lo : ℕ} {x : ℝ} (hl : value lo ≤ x) (hh : x ≤ value upper)
    (step : ∀ l r y, value l ≤ x → x ≤ value r → ∃ B ∈ f l r y, P B) :
    ∃ B ∈ t.collect f lo, P B := by
  induction t generalizing lo with
  | last y => exact step _ _ _ hl hh
  | next y m tail ih =>
    rw [collect]
    rcases le_total x (value m) with hx | hx
    · obtain ⟨B, hB, hP⟩ := step lo m y hl hx
      exact ⟨B, List.mem_append_left _ hB, hP⟩
    · obtain ⟨B, hB, hP⟩ := ih hx
      exact ⟨B, List.mem_append_right _ hB, hP⟩

theorem forest_covers (t : Band (Band (Band Plan))) {a b z : ℝ}
    (ha : value lower ≤ a ∧ a ≤ value upper)
    (hb : value lower ≤ b ∧ b ≤ value upper)
    (hz : value lower ≤ z ∧ z ≤ value upper) :
    ∃ B ∈ forest t, Contains B a b z := by
  unfold forest
  apply t.covers ha.1 ha.2
  intro a0 a1 bs aL aH
  apply bs.covers hb.1 hb.2
  intro b0 b1 zs bL bH
  apply zs.covers hz.1 hz.2
  intro z0 z1 p zL zH
  exact p.covers ⟨aL, aH, bL, bH, zL, zH⟩

def Outer (x : ℝ) := 218/1000 ≤ x ∧ x ≤ 46/10

theorem covers_outer {a b z : ℝ} (ha : Outer a) (hb : Outer b) (hz : Outer z) :
    ∃ B, Leaf B ∧ Contains B a b z := by
  have conv {x : ℝ} (hx : Outer x) : value lower ≤ x ∧ x ≤ value upper := by
    norm_num [value, lower, upper, Outer] at hx ⊢
    exact hx
  exact forest_covers mesh (conv ha) (conv hb) (conv hz)

/-- All three slopes of the dynamic problem lie in a common listed leaf. -/
theorem covers {a b z : ℝ} (ha : Static.q ≤ a ∧ a ≤ 1/Static.q)
    (hb : Static.q ≤ b ∧ b ≤ 1/Static.q) (hz : Static.q ≤ z ∧ z ≤ 1/Static.q) :
    ∃ B, Leaf B ∧ Contains B a b z := by
  have conv {x : ℝ} (hx : Static.q ≤ x ∧ x ≤ 1/Static.q) : Outer x :=
    ⟨Static.outer_domain.1.trans hx.1, hx.2.trans Static.outer_domain.2⟩
  exact covers_outer (conv ha) (conv hb) (conv hz)

#print axioms covers_outer
#print axioms covers

end
end Stitch.Cover
