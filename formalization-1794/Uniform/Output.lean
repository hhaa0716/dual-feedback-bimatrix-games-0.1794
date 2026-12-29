import Fixed.Execute

/-!
Read the rational strategy bits in increasing action order. The parser
receives only the two dimensions and the emitted bits. Each action
occupies one variable-length framed rational word.
-/
namespace Stitch.Uniform
open Bit

private def nextWord : List Bool → List Bool × List Bool
  | x :: true :: s =>
    let p := nextWord s
    (x :: p.1, p.2)
  | x :: false :: s => ([x], s)
  | _ => ([], [])

private def fractions : ℕ → List Bool → List ℚ
  | 0, _ => []
  | k+1, s =>
    let p := nextWord s
    readWire p.1 :: fractions k p.2

/-- Read the first `m` fractions as row weights and the next `n`
fractions as column weights, with zero-based action indices. -/
def readOutput (m n : ℕ) (s : List Bool) : (Fin m → ℚ) × (Fin n → ℚ) :=
  let v := fractions (m+n) s
  (fun i => v[i.val]?.getD 0, fun j => v[m+j.val]?.getD 0)

-- The framing operation in Bit.Stream is private. Its two defining
-- equations suffice to prove a round trip for the public encoder.
private theorem fractions_eq (f : List Bool → List Bool)
    (hz : f [] = []) (hs : ∀ x xs, f (x::xs) = x :: (!xs.isEmpty) :: f xs)
    (a : List ℚ) :
    fractions a.length ((a.map ratWire).flatMap f) = a := by
  have hnext (s t : List Bool) (h : s ≠ []) : nextWord (f s ++ t) = (s,t) := by
    induction s with
    | nil => contradiction
    | cons x xs ih =>
      rw [hs]
      cases xs with
      | nil => rw [hz]; rfl
      | cons y ys =>
        change nextWord (x :: true :: (f (y::ys) ++ t)) = _
        rw [nextWord, ih (by simp)]
  induction a with
  | nil => rfl
  | cons q qs ih =>
    rw [List.length_cons, List.map_cons, List.flatMap_cons, fractions,
      hnext _ _ (by simp [ratWire])]
    exact congrArg₂ List.cons (ratWire_read q) ih

variable {m n : ℕ}

theorem readOutput_ratStream (a : Fin m → ℚ) (b : Fin n → ℚ) :
    readOutput m n (ratStream a b) = (a,b) := by
  have split (f : List Bool → List Bool)
      (hz : f [] = []) (hs : ∀ x xs, f (x::xs) = x :: (!xs.isEmpty) :: f xs) :
      fractions (m+n) ((List.ofFn (fun i => ratWire (a i)) ++
        List.ofFn (fun j => ratWire (b j))).flatMap f) = List.ofFn a ++ List.ofFn b := by
    simpa only [List.length_append, List.length_ofFn, List.map_append, List.map_ofFn,
      Function.comp_def] using fractions_eq f hz hs (List.ofFn a ++ List.ofFn b)
  have h : fractions (m+n) (ratStream a b) = List.ofFn a ++ List.ofFn b := by
    unfold ratStream
    exact split _ rfl (fun _ _ => rfl)
  unfold readOutput
  rw [h]
  apply Prod.ext
  · funext i
    simp [List.getElem?_append_left (by simp : i.val < (List.ofFn a).length),
      i.isLt]
  · funext j
    simp [j.isLt]

/-- The decoded coordinates are distributions satisfying the two
regret bounds against arbitrary real mixed deviations. -/
def Solved (g : GamePair (Fin m) (Fin n)) (s : List Bool) : Prop :=
  let A := fun i j => (g.1 i j : ℝ)
  let B := fun i j => (g.2 i j : ℝ)
  ∃ (p : Game.Dist (Fin m)) (q : Game.Dist (Fin n)),
    (∀ i, ((readOutput m n s).1 i : ℝ) = p.w i) ∧
    (∀ j, ((readOutput m n s).2 j : ℝ) = q.w j) ∧
    (∀ u, Game.pay A u q - Game.pay A p q ≤ (897 : ℝ) / 5000) ∧
    (∀ v, Game.pay B p v - Game.pay B p q ≤ (897 : ℝ) / 5000)

theorem solved [NeZero m] [NeZero n] {g : GamePair (Fin m) (Fin n)}
    {p : Game.Dist (Fin m)} {q : Game.Dist (Fin n)}
    {a : Fin m → ℚ} {b : Fin n → ℚ}
    (ha : ∀ i, (a i : ℝ) = p.w i) (hb : ∀ j, (b j : ℝ) = q.w j)
    (h : Game.Nash (fun i j => (g.1 i j : ℝ)) (fun i j => (g.2 i j : ℝ)) p q) :
    Solved g (ratStream a b) := by
  unfold Solved
  rw [readOutput_ratStream]
  exact ⟨p,q,ha,hb,Complete.mixed h⟩

#print axioms readOutput_ratStream
#print axioms solved
end Stitch.Uniform
