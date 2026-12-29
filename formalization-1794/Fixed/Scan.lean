import Fixed.FanTicks

/-! One left-to-right scan returns both the value and the sum of its
operand charges. The initial maximum is supplied by its index, so even
negative inputs and the first comparison use the prescribed operands.
The recurrence visits exactly one new slot at each successor step. -/
namespace Stitch.Fixed
open Finset

variable {n : ℕ}

/-- Read the first s elements in order, charging the pair of operands
before each accumulator update. -/
def scan (q : Fin n → ℚ) (op : ℚ → ℚ → ℚ) (z : ℚ) :
    (s : ℕ) → s ≤ n → ℚ × ℕ
  | 0, _ => (z, 0)
  | s+1, h =>
    let a := scan q op z s (Nat.le_of_succ_le h)
    let b := q ⟨s, h⟩
    (op a.1 b, a.2 + ratPairTicks a.1 b)

private def pre (n s : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => i.val < s)

private theorem pre_zero (n : ℕ) : pre n 0 = ∅ := by
  simp [pre]

private theorem pre_all (n : ℕ) : pre n n = univ := by
  ext i
  simp [pre]

private theorem pre_succ {s : ℕ} (h : s < n) :
    pre n (s+1) = insert (⟨s, h⟩ : Fin n) (pre n s) := by
  ext i
  simp only [pre, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

private theorem pre_miss {s : ℕ} (h : s < n) :
    (⟨s, h⟩ : Fin n) ∉ pre n s := by
  simp [pre]

private theorem scan_prefix (q : Fin n → ℚ) (op : ℚ → ℚ → ℚ) (z : ℚ)
    (p : ℕ → ℚ) (hp : p 0 = z)
    (hs : ∀ t, ∀ ht : t < n, p (t+1) = op (p t) (q ⟨t,ht⟩))
    (s : ℕ) (h : s ≤ n) :
    scan q op z s h = (p s, ∑ i ∈ pre n s, ratPairTicks (p i.val) (q i)) := by
  induction s with
  | zero => simp [scan, hp, pre_zero]
  | succ t ih =>
    rw [scan, ih (Nat.le_of_succ_le h), hs t h, pre_succ h, sum_insert (pre_miss h)]
    simp only
    rw [Nat.add_comm]

theorem scan_sum (q : Fin n → ℚ) :
    scan q (· + ·) 0 n le_rfl = (∑ i, q i, ratSumTicks q) := by
  let p := fun s => ∑ i ∈ pre n s, q i
  have h0 : p 0 = 0 := by simp [p, pre_zero]
  have hs (s : ℕ) (h : s < n) : p (s+1) = p s + q ⟨s,h⟩ := by
    simp only [p, pre_succ h, sum_insert (pre_miss h), add_comm]
  have he := scan_prefix q (· + ·) 0 p h0 hs n le_rfl
  rw [pre_all, show p n = ∑ i, q i by simp only [p,pre_all]] at he
  exact he

private def runMax (k : Fin n) (q : Fin n → ℚ) (s : ℕ) : ℚ :=
  (insert k (pre n s)).sup' (insert_nonempty _ _) q

private theorem runMax_succ (k : Fin n) (q : Fin n → ℚ) (s : ℕ) (h : s < n) :
    runMax k q (s+1) = max (runMax k q s) (q ⟨s,h⟩) := by
  let i : Fin n := ⟨s,h⟩
  have e : insert k (pre n (s+1)) = insert i (insert k (pre n s)) := by
    rw [pre_succ h, insert_comm]
  unfold runMax
  simp only [e, sup'_insert (insert_nonempty k (pre n s)), sup_comm, i]

theorem scan_max (k : Fin n) (q : Fin n → ℚ) :
    scan q max (q k) n le_rfl = (univ.sup' ⟨k,mem_univ k⟩ q, ratMaxTicks k q) := by
  have h0 : runMax k q 0 = q k := by simp [runMax, pre_zero]
  have hn : runMax k q n = univ.sup' ⟨k,mem_univ k⟩ q := by simp [runMax, pre_all]
  have he := scan_prefix q max (q k) (runMax k q) h0 (runMax_succ k q) n le_rfl
  rw [pre_all, hn] at he
  exact he

#print axioms scan_sum
#print axioms scan_max
end Stitch.Fixed
