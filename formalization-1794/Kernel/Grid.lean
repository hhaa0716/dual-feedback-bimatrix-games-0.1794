import Numeric.Sound

/-!
The kernel replay separates address arithmetic from witness arithmetic.
Each cell is the complete z-band, with its actual refinements, above
one pair of coarse a and b intervals. The flattening theorem is
independent of the arithmetic checker and of any external index.
-/
namespace Stitch.Kernel
open Cover

def bands {α β : Type} (f : Nat → Nat → α → β) (lo : Nat) : Band α → List β
  | .last x => [f lo upper x]
  | .next x m tail => f lo m x :: bands f m tail

theorem flatten {α : Type} (t : Band α) (lo : Nat) (f : Nat → Nat → α → List Box) :
    (bands f lo t).flatten = t.collect f lo := by
  induction t generalizing lo with
  | last x => simp [bands, Band.collect]
  | next x m tail ih => rw [bands, Band.collect, List.flatten_cons, ih]

def columns (a₀ a₁ : Nat) (bs : Band (Band Plan)) : List (List Box) :=
  bands (fun b₀ b₁ zs =>
    zs.collect (fun z₀ z₁ p => p.expand ⟨a₀,a₁,b₀,b₁,z₀,z₁⟩) lower) lower bs

def grid : List (List (List Box)) := bands columns lower mesh
def line (i : Nat) := (grid[i]?).getD []
def cell (i j : Nat) := ((line i)[j]?).getD []

theorem flatten_grid : (grid.map List.flatten).flatten = leaves := by
  have h {α β γ : Type} (t : Band α) (l : Nat) (f : Nat → Nat → α → β)
      (g : β → γ) : (bands f l t).map g = bands (fun a b x => g (f a b x)) l t := by
    induction t generalizing l with
    | last x => rfl
    | next x m tail ih => rw [bands, List.map_cons, bands, ih]
  rw [grid, h, flatten, leaves, forest]
  simp only [columns, flatten]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem dimensions : grid.length = 28 ∧ (grid.all fun r => r.length == 34) = true := by
  decide +kernel

def All (P : Box → Prop) (xs : List Box) : Prop := ∀ b ∈ xs, P b
def Span (R : Nat → Prop) (l h : Nat) : Prop := ∀ i, l ≤ i → i < h → R i
def Cell (P : Box → Prop) (i j : Nat) := All P (cell i j)
def Row (P : Box → Prop) (i : Nat) := Span (Cell P i) 0 34

theorem full {P : Box → Prop} (ok : Span (Row P) 0 28) : ∀ b, Leaf b → P b := by
  intro b hb
  change b ∈ leaves at hb
  rw [← flatten_grid] at hb
  obtain ⟨xs, hx, h⟩ := List.mem_flatten.mp hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, hv, hb⟩ := List.mem_flatten.mp h
  obtain ⟨i, hi, hri⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, hvj⟩ := List.mem_iff_getElem.mp hv
  have el : line i = r := by rw [line, List.getElem?_eq_getElem hi, hri]; rfl
  have ec : cell i j = v := by rw [cell, el, List.getElem?_eq_getElem hj, hvj]; rfl
  have n : r.length = 34 := beq_iff_eq.mp (List.all_eq_true.mp dimensions.2 r hr)
  exact ok i (Nat.zero_le _) (dimensions.1 ▸ hi) j (Nat.zero_le _) (n ▸ hj)
    b (ec.symm ▸ hb)

theorem once {R : Nat → Prop} {i : Nat} (h : R i) : Span R i (i+1) := by
  intro j hj hk
  exact (show i = j by omega) ▸ h

theorem splice {R : Nat → Prop} {i j k : Nat} (h : Span R i j) (g : Span R j k) :
    Span R i k := by
  intro l hi hk
  exact (Nat.lt_or_ge l j).elim (h l hi) (fun hl => g l hl hk)

theorem cons {P : Box → Prop} {x xs} (h : P x) (g : All P xs) : All P (x :: xs) := by
  intro b hb
  exact (List.mem_cons.mp hb).elim (fun he => he.symm ▸ h) (g b)

theorem empty {P : Box → Prop} : All P [] := by
  intro _ h
  cases h

theorem join {P : Box → Prop} {xs ys} (h : All P xs) (g : All P ys) : All P (xs ++ ys) := by
  intro b hb
  exact (List.mem_append.mp hb).elim (h b) (g b)

theorem close {P : Box → Prop} (i j : Nat) {xs : List Box} (h : All P xs)
    (he : xs = cell i j) : Cell P i j := by
  unfold Cell
  exact he ▸ h

def Checked (u : Box) : Prop := ∃ g d vs, IntCert.checkLeaf u g d = some vs

/-- Data words contain six successive little-endian 48-bit multipliers.
The proof uses this function to build possible witnesses. It makes no
assumption that they have been correctly encoded. -/
def unpack (f : Nat → Nat) (r t : Nat) : IntCert.Dual :=
  let v := f r >>> (288*t)
  let w (i : Nat) : Int := Int.ofNat ((v >>> (48*i)) % 281474976710656)
  ⟨w 0,w 1,w 2,w 3,w 4,w 5⟩

#print axioms dimensions
#print axioms full
end Stitch.Kernel
