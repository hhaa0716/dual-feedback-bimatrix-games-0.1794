import Tape.NatDiv

/-!
# A binary Euclidean algorithm with a polynomial clock

The step preserves the gcd, freezes the pair once the first component vanishes,
and at least halves that component every two iterations. The iteration count
is therefore twice the first operand's bit length, including for zero inputs.
-/
namespace Stitch.Tape

private def nextPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 = 0 then p else (p.2 % p.1, p.1)

private def euclid (p : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p
  | n+1 => nextPair (euclid p n)

private lemma euclid_inv (p : ℕ × ℕ) (i : ℕ) :
    Nat.gcd (euclid p i).1 (euclid p i).2 = Nat.gcd p.1 p.2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [euclid, ← ih]
    unfold nextPair
    split
    · rfl
    · exact (Nat.gcd_rec _ _).symm

private lemma euclid_bound (p : ℕ × ℕ) (i : ℕ) :
    (euclid p i).1 ≤ max p.1 p.2 ∧ (euclid p i).2 ≤ max p.1 p.2 := by
  induction i with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ i ih =>
    rw [euclid, nextPair]
    split
    · exact ih
    · exact ⟨(Nat.mod_le _ _).trans ih.2, ih.1⟩

private lemma halve_pair (p : ℕ × ℕ) :
    (nextPair (nextPair p)).1 * 2 ≤ p.1 := by
  by_cases h : p.1 = 0
  · simp [nextPair, h]
  let r := p.2 % p.1
  have hr : r < p.1 := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  have hn : nextPair p = (r, p.1) := if_neg h
  rw [hn, nextPair]
  change (if r = 0 then (r, p.1) else (p.1 % r, r)).1 * 2 ≤ p.1
  split
  · simp_all
  · rename_i hne
    change p.1 % r * 2 ≤ p.1
    have hmod := Nat.mod_lt p.1 (Nat.pos_of_ne_zero hne)
    have hsub : p.1 % r ≤ p.1 - r := by
      rw [Nat.mod_eq_sub_mod hr.le]
      exact Nat.mod_le _ _
    omega

private lemma euclid_halves (p : ℕ × ℕ) (i : ℕ) :
    (euclid p (i+i)).1 * 2^i ≤ p.1 := by
  induction i with
  | zero => simp [euclid]
  | succ i ih =>
    rw [show i+1+(i+1) = i+i+1+1 by omega, euclid, euclid, pow_succ',
      ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (halve_pair _)).trans ih

private lemma euclid_correct (a b : ℕ) :
    (euclid (a,b) (a.size+a.size)).2 = Nat.gcd a b := by
  have h : (euclid (a,b) (a.size+a.size)).1 * 2^a.size < 2^a.size :=
    (euclid_halves (a,b) a.size).trans_lt (Nat.lt_size_self a)
  have hz : (euclid (a,b) (a.size+a.size)).1 = 0 := by
    by_contra hn
    exact h.not_ge (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))
  simpa only [hz, Nat.gcd_zero_left] using euclid_inv (a,b) (a.size+a.size)

private lemma euclid_size (a b i : ℕ) :
    (euclid (a,b) i).1.size ≤ a.size + b.size ∧
    (euclid (a,b) i).2.size ≤ a.size + b.size := by
  have hm : (max a b).size ≤ a.size + b.size := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  obtain ⟨h, k⟩ := euclid_bound (a,b) i
  exact ⟨(Nat.size_le_size h).trans hm, (Nat.size_le_size k).trans hm⟩

private lemma first_step (p : ℕ × ℕ) (i : ℕ) :
    (if (euclid p i).1 = 0 then (euclid p i).1 else (euclid p i).2 % (euclid p i).1)
      = (euclid p (i+1)).1 := by
  rw [euclid, nextPair]; split <;> rfl

private lemma second_step (p : ℕ × ℕ) (i : ℕ) :
    (if (euclid p i).1 = 0 then (euclid p i).2 else (euclid p i).1)
      = (euclid p (i+1)).2 := by
  rw [euclid, nextPair]; split <;> rfl

variable {X : Type} {E : X → W} {m n : X → ℕ}

/-- Binary gcd runs in polynomial time, including on zero inputs. -/
theorem B.gcd (a : B E m) (b : B E n) : B E (fun x => Nat.gcd (m x) (n x)) := by
  let s : X → ℕ → ℕ := fun x i => (euclid (m x, n x) i).1
  let t : X → ℕ → ℕ := fun x i => (euclid (m x, n x) i).2
  have h := B.iter₂ (s := s) (t := t) (a.size.add a.size) a b
    (a.size.bound.add b.size.bound) (fun x i _ => euclid_size (m x) (n x) i)
    (by
      intro F _ _ u v
      have zero := B.eq u (B.const 0)
      exact ⟨B.congr (B.ite zero u (v.mod u)) (fun _ => first_step _ _),
        B.congr (B.ite zero v u) (fun _ => second_step _ _)⟩)
  exact B.congr h.2 (fun x => euclid_correct (m x) (n x))

end Stitch.Tape
