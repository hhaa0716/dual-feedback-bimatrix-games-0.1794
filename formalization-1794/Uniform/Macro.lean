import Uniform.TM
import Uniform.Template

/-!
# Compiling arithmetic in a uniform template

Numbers are unary on distinct stacks. An expression adds its value to its
destination, preserving the input stacks, returning its temporary stacks empty
and leaving the rest of the store alone. Bounds cover both time and output.
-/
namespace Stitch.Uniform.Macro
open Function Polynomial

variable {K : Type} [DecidableEq K] {k : ℕ}

private abbrev U (n : ℕ) := List.replicate n true

/-- Execute precisely the iterations described by a finite sequence of stores. -/
private theorem repeat_run (a : K) (c : Cmd K) (n t : ℕ) (S : ℕ → Store K)
    (last : S n a = [])
    (step : ∀ i < n, S i a ≠ [] ∧ Runs c (S i) (S (i+1)) t) :
    Runs (.loop a c) (S 0) (S n) (n * (t + 1) + 1) := by
  induction n generalizing S with
  | zero =>
    simpa using (Runs.done (p := c) last)
  | succ n ih =>
    obtain ⟨h, b⟩ := step 0 (by omega)
    have tail := ih (fun i => S (i+1)) last (fun i hi => step (i+1) (by omega))
    exact (Runs.more h b tail).up (by rw [Nat.succ_mul]; omega)

private theorem push_to {a : K} {s t : Store K}
    (h : update s a (true :: s a) = t) : Runs (.push a true) s t 1 := by
  subst t
  exact .push

private theorem pop_to {a : K} {s t : Store K}
    (h : update s a (s a).tail = t) : Runs (.pop a) s t 1 := by
  subst t
  exact .pop

private def writeN (d : K) : ℕ → Cmd K
  | 0 => .skip
  | n+1 => .seq (writeN d n) (.push d true)

private theorem writeN_run (n : ℕ) (s : Store K) (d : K) :
    Runs (writeN d n) s (update s d (U n ++ s d)) (n+1) := by
  induction n with
  | zero =>
    simp [writeN, U]
    exact .skip
  | succ n ih =>
    refine Runs.seq ih (push_to ?_)
    simp [U, List.replicate_succ]

/-- Transfer an entire unary stack, erasing the source. -/
private def drain (a d : K) : Cmd K :=
  .loop a (.seq (.pop a) (.push d true))

private theorem drain_run (s : Store K) (a d : K) (n : ℕ)
    (h : a ≠ d) (ha : s a = U n) :
    Runs (drain a d) s (update (update s a []) d (U n ++ s d)) (n * 3 + 1) := by
  let S : ℕ → Store K := fun i => update (update s a (U (n-i))) d (U i ++ s d)
  have init : S 0 = s := by simp [S, ← ha, U]
  have last : S n = update (update s a []) d (U n ++ s d) := by simp [S, U]
  suffices Runs (drain a d) (S 0) (S n) (n * 3 + 1) by rwa [init, last] at this
  refine repeat_run a _ n 2 S (by simp [S, h, U]) ?_
  intro i hi
  have hsub : n-i = n-(i+1)+1 := by omega
  constructor
  · simp [S, h, hsub, U]
  · refine Runs.seq (m := 1) .pop (push_to ?_)
    simp [S, h, h.symm, update_comm h.symm, U, hsub, List.replicate_succ]

/-- Copy a unary stack to the destination through a single empty temporary stack. -/
private def copy (a d r : K) : Cmd K :=
  .seq (.loop a (.seq (.pop a) (.seq (.push d true) (.push r true)))) (drain r a)

private theorem copy_run (s : Store K) (a d r : K) (n : ℕ)
    (h : a ≠ d) (hr : r ≠ a) (hd : r ≠ d) (ha : s a = U n) (he : s r = []) :
    Runs (copy a d r) s (update s d (U n ++ s d)) (n * 4 + 1 + (n * 3 + 1)) := by
  let S : ℕ → Store K := fun i =>
    update (update (update s a (U (n-i))) d (U i ++ s d)) r (U i)
  have init : S 0 = s := by simp [S, ← ha, U, he]
  have first : Runs (.loop a (.seq (.pop a) (.seq (.push d true) (.push r true))))
      (S 0) (S n) (n * 4 + 1) := by
    refine repeat_run a _ n 3 S (by simp [S, h, hr.symm, U]) ?_
    intro i hi
    have hsub : n-i = n-(i+1)+1 := by omega
    constructor
    · simp [S, h, hr.symm, hsub, U]
    · refine Runs.seq (m := 2) .pop (Runs.seq (m := 1) .push (push_to ?_))
      simp [S, h, hr.symm, h.symm, hd.symm, update_comm hr, update_comm hd,
        update_comm h.symm, U, hsub, List.replicate_succ]
  have back := drain_run (S n) r a n hr (by simp [S])
  rw [init] at first
  have post : update (update (S n) r []) a (U n ++ S n a) = update s d (U n ++ s d) := by
    funext i
    by_cases ir : i = r
    · subst i; simp [hr, hd, he]
    by_cases ia : i = a
    · subst i; simp [S, hr.symm, h, ha, U]
    simp [S, update_apply, ir, ia]
  rw [post] at back
  exact .seq first back

private theorem drain_empty (s : Store K) (a d : K) (n : ℕ)
    (h : a ≠ d) (he : s a = []) :
    Runs (drain a d) (update s a (U n)) (update s d (U n ++ s d)) (n * 3 + 1) := by
  have h0 : update s a [] = s := by rw [← he, update_eq_self]
  simpa [h.symm, h0] using drain_run (update s a (U n)) a d n h (by simp)

private theorem erase_run (s : Store K) (a : K) (n : ℕ) (h : s a = []) :
    Runs (.loop a (.pop a)) (update s a (U n)) s (n * 2 + 1) := by
  let S : ℕ → Store K := fun i => update s a (U (n-i))
  have last : S n = s := by simp [S, U, h]
  suffices Runs (.loop a (.pop a)) (S 0) (S n) (n * 2 + 1) by rwa [last] at this
  refine repeat_run a _ n 1 S (by simp [S, U]) ?_
  intro i hi
  constructor
  · simp [S, U, show n-i = n-(i+1)+1 by omega]
  · exact pop_to (by simp [S, U, Nat.sub_sub])

/-- Binary operators consume two arguments, with a third stack reserved for scratch.
The bound also dominates the numerical result. -/
private def Primitive (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {K : Type} [DecidableEq K] (a b r d : K),
    a ≠ b → r ≠ a → r ≠ b → a ≠ d → b ≠ d → r ≠ d → ∃ c : Cmd K,
    ∀ (s : Store K) (m n : ℕ), s a = [] → s b = [] → s r = [] →
    f m n ≤ (m+1)*(n+1)*10 ∧
    Runs c (update (update s a (U m)) b (U n))
      (update s d (U (f m n) ++ s d)) ((m+1)*(n+1)*10)

private theorem plus : Primitive (· + ·) := by
  intro K inst a b r d hab _ _ had hbd _
  refine ⟨.seq (drain b d) (drain a d), ?_⟩
  intro s m n ha hb _
  have run₁ := drain_empty (update s a (U m)) b d n hbd (by simp [hab.symm, hb])
  have run₂ := drain_empty (update s d (U n ++ s d)) a d m had (by simp [had, ha])
  rw [update_comm had, update_of_ne had.symm] at run₁
  have both := run₁.seq run₂
  simp only [update_self, update_idem, ← List.append_assoc, U, ← List.replicate_add] at both
  constructor
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  · exact both.up (by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)

private theorem minus : Primitive (· - ·) := by
  intro K inst a b r d hab _ _ had _ _
  let c := Cmd.seq (.pop b) (.pop a)
  refine ⟨.seq (.loop b c) (drain a d), ?_⟩
  intro s m n ha hb _
  let S : ℕ → Store K := fun i => update (update s a (U (m-i))) b (U (n-i))
  have cancel : Runs (.loop b c) (S 0) (S n) (n * 3 + 1) := by
    refine repeat_run b c n 2 S (by simp [S, U]) ?_
    intro i hi
    constructor
    · simp [S, U, show n-i = n-(i+1)+1 by omega]
    · refine Runs.seq (m := 1) .pop (pop_to ?_)
      simp [S, hab, update_comm hab.symm, U, Nat.sub_sub]
  have last : S n = update s a (U (m-n)) := by
    simp [S, U, update_comm hab, ← hb]
  rw [last] at cancel
  have both := cancel.seq (drain_empty s a d (m-n) had ha)
  constructor
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  · exact both.up (by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)

private theorem times : Primitive (· * ·) := by
  intro K inst a b r d hab hra hrb had hbd hrd
  let c := Cmd.seq (.pop a) (copy b d r)
  refine ⟨.seq (.loop a c) (.loop b (.pop b)), ?_⟩
  intro s m n ha hb hr
  let S : ℕ → Store K := fun i =>
    update (update (update s a (U (m-i))) b (U n)) d (U (i*n) ++ s d)
  have init : S 0 = update (update s a (U m)) b (U n) := by
    simp [S, U, update_comm hbd, update_comm had]
  have last : S m = update (update s d (U (m*n) ++ s d)) b (U n) := by
    simp [S, U, update_comm hbd, ← ha]
  have prod : Runs (.loop a c) (S 0) (S m)
      (m * (1 + (n * 4 + 1 + (n * 3 + 1)) + 1) + 1) := by
    refine repeat_run a c m _ S (by simp [S, hab, had, U]) ?_
    intro i hi
    constructor
    · simp [S, hab, had, U, show m-i = m-(i+1)+1 by omega]
    · let t := update (S i) a ((S i a).tail)
      have push := copy_run t b d r n hbd hrb hrd
        (by simp [t, S, hab.symm, hbd]) (by simp [t, S, hra, hrb, hrd, hr])
      have eq : update t d (U n ++ t d) = S (i+1) := by
        simp [t, S, had, hab, update_comm had.symm, update_comm hab.symm,
          U, Nat.sub_sub, Nat.succ_mul, Nat.add_comm (i*n) n, ← List.append_assoc]
      rw [eq] at push
      exact .seq .pop push
  rw [init, last] at prod
  have both := prod.seq (erase_run _ b n (by simp [hbd, hb]))
  constructor
  · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  · refine both.up ?_
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
    omega

private def Realizes (f : State k → ℕ) : Prop :=
  ∃ n : ℕ, ∃ p : Polynomial ℕ,
  ∀ {K : Type} [DecidableEq K] (src : Fin k → K) (dst : K) (tmp : ℕ → K),
    (∀ i<n, ∀ j<n, tmp i = tmp j → i=j) →
    (∀ i<n, tmp i ≠ dst) →
    (∀ i<n, ∀ j, tmp i ≠ src j) →
    (∀ j, dst ≠ src j) →
    ∃ c : Cmd K, ∀ (x : State k) (b : ℕ) (s : Store K),
      (∀ i, x i ≤ b) → (∀ i, s (src i) = U (x i)) →
      (∀ i<n, s (tmp i) = []) →
      f x ≤ p.eval b ∧ Runs c s (update s dst (U (f x) ++ s dst)) (p.eval b)

private theorem constant (n : ℕ) : Realizes (k := k) (fun _ => n) := by
  refine ⟨0, C (n+1), ?_⟩
  intro K inst src dst tmp _ _ _ _
  refine ⟨writeN dst n, ?_⟩
  intro x b s _ _ _
  rw [eval_C]
  exact ⟨Nat.le_succ _, writeN_run _ _ _⟩

private theorem input (i : Fin k) : Realizes (fun x => x i) := by
  refine ⟨1, X * C 7 + C 2, ?_⟩
  intro K inst src dst tmp _ hd hs hds
  refine ⟨copy (src i) dst (tmp 0), ?_⟩
  intro x b s hx hu he
  have h := hx i
  simp only [eval_add, eval_mul, eval_X, eval_C]
  exact ⟨by omega, (copy_run s _ _ _ _ (hds i).symm (hs 0 (by decide) i) (hd 0 (by decide))
    (hu i) (he 0 (by decide))).up (by omega)⟩

/-- The first two fresh stacks receive the operands and the third is used for
the primitive operation. Both subprograms can use the same remaining stacks. -/
private theorem binary {op : ℕ → ℕ → ℕ} {f g : State k → ℕ}
    (hop : Primitive op) (hf : Realizes f) (hg : Realizes g) :
    Realizes (fun x => op (f x) (g x)) := by
  obtain ⟨n, p, left⟩ := hf
  obtain ⟨m, q, right⟩ := hg
  refine ⟨max n m + 3, p + q + (p + C 1) * (q + C 1) * C 10, ?_⟩
  intro K inst src dst tmp inj hd hs _
  have hne : ∀ i < max n m + 3, ∀ j < max n m + 3, i ≠ j → tmp i ≠ tmp j :=
    fun i hi j hj h eq => h (inj i hi j hj eq)
  let t := fun i => tmp (i+3)
  have ht : ∀ i < max n m, ∀ j < max n m, t i = t j → i = j := by
    intro i hi j hj e
    have hh := inj (i+3) (by omega) (j+3) (by omega) e
    omega
  obtain ⟨u, hu⟩ := left src (tmp 0) t
    (fun i hi j hj => ht i (by omega) j (by omega))
    (fun i hi => hne (i+3) (by omega) 0 (by omega) (by omega))
    (fun i hi => hs (i+3) (by omega)) (hs 0 (by omega))
  obtain ⟨v, hv⟩ := right src (tmp 1) t
    (fun i hi j hj => ht i (by omega) j (by omega))
    (fun i hi => hne (i+3) (by omega) 1 (by omega) (by omega))
    (fun i hi => hs (i+3) (by omega)) (hs 1 (by omega))
  have h01 := hne 0 (by omega) 1 (by omega) (by decide)
  obtain ⟨w, hw⟩ := hop (tmp 0) (tmp 1) (tmp 2) dst h01
    (hne 2 (by omega) 0 (by omega) (by decide))
    (hne 2 (by omega) 1 (by omega) (by decide))
    (hd 0 (by omega)) (hd 1 (by omega)) (hd 2 (by omega))
  refine ⟨.seq (.seq u v) w, ?_⟩
  intro x b s hx hsrc he
  have e0 := he 0 (by omega)
  have e1 := he 1 (by omega)
  obtain ⟨fx, run₁⟩ := hu x b s hx hsrc (fun i hi => he (i+3) (by omega))
  rw [e0, List.append_nil] at run₁
  obtain ⟨gx, run₂⟩ := hv x b (update s (tmp 0) (U (f x))) hx
    (fun i => by rw [update_of_ne (hs 0 (by omega) i).symm, hsrc])
    (fun i hi => by
      change update s _ _ (tmp (i+3)) = []
      rw [update_of_ne (hne (i+3) (by omega) 0 (by omega) (by omega)), he _ (by omega)])
  rw [update_of_ne h01.symm, e1, List.append_nil] at run₂
  obtain ⟨bound, run₃⟩ := hw s (f x) (g x) e0 e1 (he 2 (by omega))
  have le := Nat.mul_le_mul_right 10
    (Nat.mul_le_mul (Nat.succ_le_succ fx) (Nat.succ_le_succ gx))
  simp only [eval_add, eval_mul, eval_C]
  exact ⟨bound.trans (le.trans (Nat.le_add_left _ _)),
    .seq (.seq run₁ run₂) (run₃.up le)⟩

/-- Compile a fixed arithmetic template independently of the values and their bound.
The number of temporary stacks and the polynomial depend only on the template. -/
theorem expr (e : Expr k) :
    ∃ n : ℕ, ∃ p : Polynomial ℕ,
    ∀ {K : Type} [DecidableEq K] (src : Fin k → K) (dst : K) (tmp : ℕ → K),
      (∀ i<n, ∀ j<n, tmp i = tmp j → i=j) →
      (∀ i<n, tmp i ≠ dst) →
      (∀ i<n, ∀ j, tmp i ≠ src j) →
      (∀ j, dst ≠ src j) →
      ∃ c : Cmd K, ∀ (x : State k) (b : ℕ) (s : Store K),
        (∀ i, x i ≤ b) → (∀ i, s (src i) = List.replicate (x i) true) →
        (∀ i<n, s (tmp i) = []) →
        e.eval x ≤ p.eval b ∧ Runs c s
          (update s dst (List.replicate (e.eval x) true ++ s dst)) (p.eval b) := by
  change Realizes e.eval
  induction e with
  | const n => exact constant n
  | var i => exact input i
  | add u v hu hv => exact binary plus hu hv
  | sub u v hu hv => exact binary minus hu hv
  | mul u v hu hv => exact binary times hu hv

end Stitch.Uniform.Macro
