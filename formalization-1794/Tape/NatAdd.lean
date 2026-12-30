import Tape.NatCore

/-!
Binary addition and truncated subtraction. A single ripple pass from least to
most significant bits covers both operations, changing only the carry rule.
The boolean flag is the borrow in subtraction. Low bits are stored in reverse
order and normalized only once, at the end of the pass.
-/
namespace Stitch.Tape

namespace Ripple

private def digit (u v c : Bool) := (u ^^ v) ^^ c

private def carry (d u v c : Bool) : Bool :=
  let w := if d then !u else u
  (w && v) || (w && c) || (v && c)

/-- Process exactly `i` low bits, using zero above each operand's bit length.
When `d` is true the transition uses the subtraction borrow rule. -/
private def scan (d : Bool) (m n : ℕ) : ℕ → Bool × W
  | 0 => (false, [])
  | i + 1 =>
    let a := (m >>> i).bodd
    let b := (n >>> i).bodd
    let z := scan d m n i
    (carry d a b z.1, digit a b z.1 :: z.2)

private theorem len (d : Bool) (m n i : ℕ) : (scan d m n i).2.length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [scan, List.length_cons, ih]

private theorem high (l : W) (b : Bool) :
    ofBits (l ++ [b]) = ofBits l + 2 ^ l.length * b.toNat := by
  induction l with
  | nil => simp [ofBits, Nat.bit_val]
  | cons a l ih =>
    change Nat.bit a (ofBits (l ++ [b])) = Nat.bit a (ofBits l) + 2 ^ (l.length+1) * b.toNat
    rw [ih, Nat.bit_val, Nat.bit_val, Nat.pow_succ, Nat.mul_comm (2 ^ l.length) 2,
      Nat.mul_assoc 2 (2 ^ l.length), Nat.mul_add]
    omega

/-- Place operand two and the carry on the relevant side of the equation. -/
private def term (enable : Bool) (n : ℕ) (c : Bool) :=
  if enable then n + c.toNat else 0

private theorem local_eq (d : Bool) (m n : ℕ) (c : Bool) :
    m + term (!d) n c + 2 * term d (n >>> 1) (carry d m.bodd n.bodd c) =
    term d n c + 2 * (m >>> 1 + term (!d) (n >>> 1) (carry d m.bodd n.bodd c)) +
      (digit m.bodd n.bodd c).toNat := by
  have hu := Nat.mod_two_of_bodd m
  have hv := Nat.mod_two_of_bodd n
  cases u : m.bodd <;> cases v : n.bodd <;> cases c <;> cases d <;>
    simp [u, v, digit, carry, term, Nat.shiftRight_one] at hu hv ⊢ <;> omega

/-- After `i` steps the low part has been computed. The unprocessed high parts
and carry or borrow are still worth `2^i` times their values. For subtraction,
the equation places the subtrahend on the opposite side to avoid truncation. -/
private theorem total (d : Bool) (m n i : ℕ) :
    m + term (!d) n false + 2^i * term d (n >>> i) (scan d m n i).1 =
    term d n false + 2^i * ((m >>> i) + term (!d) (n >>> i) (scan d m n i).1) +
      ofBits (scan d m n i).2.reverse := by
  induction i with
  | zero =>
    simp only [scan, Nat.pow_zero, Nat.one_mul, Nat.shiftRight_zero]
    have : ofBits ([] : W).reverse = 0 := rfl
    omega
  | succ i ih =>
    have step := congrArg (fun x => 2^i * x)
      (local_eq d (m >>> i) (n >>> i) (scan d m n i).1)
    simp only [Nat.mul_add, ← Nat.mul_assoc] at step
    simp only [Nat.mul_add] at ih
    simp only [scan, List.reverse_cons, high, List.length_reverse, len, Nat.pow_succ,
      Nat.shiftRight_add, Nat.mul_add]
    omega

private theorem done (m n : ℕ) :
    (m >>> (m.size + n.size)) = 0 ∧ (n >>> (m.size + n.size)) = 0 := by
  simp only [Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.div_eq_of_lt (Nat.size_le.mp (by omega)),
    Nat.div_eq_of_lt (Nat.size_le.mp (by omega))⟩

private theorem add_eq (m n : ℕ) :
    let z := scan false m n (m.size + n.size)
    ofBits (z.1 :: z.2).reverse = m + n := by
  have h := total false m n (m.size + n.size)
  obtain ⟨ha,hb⟩ := done m n
  simp [term, ha, hb] at h
  simp only [List.reverse_cons, high, List.length_reverse, len]
  omega

private theorem sub_eq (m n : ℕ) :
    let z := scan true m n (m.size + n.size)
    (if z.1 then 0 else ofBits z.2.reverse) = m - n := by
  have h := total true m n (m.size + n.size)
  obtain ⟨ha,hb⟩ := done m n
  have hl := Nat.size_le.mp (size_ofBits_le (scan true m n (m.size+n.size)).2.reverse)
  simp only [List.length_reverse, len] at hl
  dsimp only
  cases e : (scan true m n (m.size+n.size)).1 <;>
    simp [term, ha, hb, e] at h ⊢ <;> omega

variable {X : Type} {E : X → W} {m n : X → ℕ}

private theorem bool_map {u : X → Bool} (h : BP E u) (f : X → Bool → Bool)
    (branch : ∀ a, BP E (fun x => f x a)) : BP E (fun x => f x (u x)) :=
  BP.congr (BP.ite h.eq_true (branch true) (branch false))
    (fun x => by cases u x <;> rfl)

private theorem gate {u v w : X → Bool} (f : Bool → Bool → Bool → Bool)
    (a : BP E u) (b : BP E v) (c : BP E w) :
    BP E (fun x => f (u x) (v x) (w x)) := by
  refine bool_map a (fun x i => f i (v x) (w x)) (fun i => ?_)
  refine bool_map b (fun x j => f i j (w x)) (fun j => ?_)
  exact bool_map c (fun _ k => f i j k) (fun k => BP.const _)

/-- The carry occupies one extra bit at the head, so after `i` steps the
entire loop state has length `i + 1`. -/
private def pack (z : Bool × W) := z.1 :: z.2

private theorem run (d : Bool) (a : B E m) (b : B E n) :
    P E (fun x => pack (scan d (m x) (n x) ((m x).size + (n x).size))) := by
  let t := fun x => (m x).size + (n x).size
  let s := fun x i => pack (scan d (m x) (n x) i)
  have ht : U E t := a.size.add b.size
  refine P.iter (s := s) ht (P.const [false]) ?_ ?_
  · obtain ⟨q,hq⟩ := ht.bound.add (Small.const 1)
    refine ⟨q, fun x i hi => ?_⟩
    simp only [s, pack, List.length_cons, len]
    exact (Nat.succ_le_succ hi).trans (hq x)
  · have env := P.env E t s
    have idx := U.idx E t s
    have prev := P.prev E t s
    have u := B.bodd (B.shiftRight (B.comp (B.along a (fun y : Step t => y.1)) env) idx)
    have v := B.bodd (B.shiftRight (B.comp (B.along b (fun y : Step t => y.1)) env) idx)
    have z : BP (state (n := t) E s)
        (fun y => (scan d (m y.1) (n y.1) y.2.val).1) := prev.head
    exact BP.cons (gate (carry d) u v z) (BP.cons (gate digit u v z) prev.tail)

end Ripple
open Ripple

variable {X : Type} {E : X → W} {m n : X → ℕ}

theorem B.add (a : B E m) (b : B E n) : B E (fun x => m x + n x) :=
  B.congr (B.ofBits (P.rev (run false a b))) (fun x => add_eq (m x) (n x))

theorem B.sub (a : B E m) (b : B E n) : B E (fun x => m x - n x) := by
  have z := run true a b
  exact B.congr (B.ite z.head.eq_true (B.const 0) (B.ofBits z.tail.rev))
    (fun x => sub_eq (m x) (n x))

end Stitch.Tape
