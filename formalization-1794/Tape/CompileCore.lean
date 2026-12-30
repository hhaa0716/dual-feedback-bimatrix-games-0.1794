import Tape.Core

/-! A fixed scratch area is specified by a prefix of an array of registers.
Every compiled command modifies just its active word and restores all scratch
registers to blank. The linear overhead constant may depend on the program. -/
namespace Stitch.Tape
open Uniform Function

structure Fresh {K : Type} (i : K) (r : ℕ → K) (d : ℕ) : Prop where
  sep : ∀ j, j < d → i ≠ r j
  inj : ∀ j, j < d → ∀ k, k < d → r j = r k → j = k

theorem Fresh.take {K : Type} {i : K} {r : ℕ → K} {d : ℕ}
    (h : Fresh i r d) {m : ℕ} (hle : m ≤ d) : Fresh i r m :=
  ⟨fun j hj => h.sep j (hj.trans_le hle),
    fun j hj k hk => h.inj j (hj.trans_le hle) k (hk.trans_le hle)⟩

def Implements (p : Prog) : Prop :=
  ∃ d B : ℕ, ∀ {K : Type} [DecidableEq K] (i : K) (r : ℕ → K), Fresh i r d →
    ∃ c : Cmd K, ∀ {x y : W} {n : ℕ}, Run p x y n → ∀ s : Store K,
      s i = x → (∀ j, j < d → s (r j) = []) → Runs c s (update s i y) (B*(n+1))

/-- An outermost instruction before budget weakening. -/
def Instruction (p : Prog) (x y : W) (t : ℕ) : Prop :=
  match p with
  | .ident => y = x ∧ t = x.length + 1
  | .nil => y = [] ∧ t = x.length + 1
  | .push b => y = b :: x ∧ t = x.length + 2
  | .pop => y = x.tail ∧ t = x.length + 1
  | .fst => ∃ z, x = pair y z ∧ t = x.length + 1
  | .snd => ∃ z, x = pair z y ∧ t = x.length + 1
  | .fork p q => ∃ u v n m, y = pair u v ∧ t = 2*n+m+2 ∧ Run p x u n ∧ Run q x v m
  | .comp p q => ∃ u n m, t = n+m ∧ Run p x u n ∧ Run q u y m
  | .test f p q => ∃ n, t = n+1 ∧ Run (if f x.head? then p else q) x y n
  | .loop p => ∃ (u : W) (s : ℕ → W) (n : ℕ), x = pair u (s 0) ∧ y = s u.length ∧
      t = x.length + 1 + u.length*(n+1) ∧ (∀ j, j < u.length → Run p (s j) (s (j+1)) n)

theorem instruction {p : Prog} {x y : W} {t : ℕ} (h : Run p x y t) :
    ∃ k, k ≤ t ∧ Instruction p x y k := by
  induction h with
  | ident | nil | push | pop => exact ⟨_, le_rfl, rfl, rfl⟩
  | fst | snd => exact ⟨_, le_rfl, _, rfl, rfl⟩
  | fork a b => exact ⟨_, le_rfl, _, _, _, _, rfl, rfl, a, b⟩
  | comp a b => exact ⟨_, le_rfl, _, _, _, rfl, a, b⟩
  | test a => exact ⟨_, le_rfl, _, rfl, a⟩
  | @loop p u s n a => exact ⟨_, le_rfl, u, s, n, rfl, rfl, rfl, a⟩
  | up _ le ih =>
    obtain ⟨k,hk,h⟩ := ih
    exact ⟨k,hk.trans le,h⟩

theorem run_loop_cases {p : Prog} {x y : W} {t : ℕ} (h : Run (.loop p) x y t) :
    ∃ (u : W) (s : ℕ → W) (n : ℕ), x = pair u (s 0) ∧ y = s u.length ∧
      (pair u (s 0)).length + 1 + u.length*(n+1) ≤ t ∧
      (∀ j, j < u.length → Run p (s j) (s (j+1)) n) := by
  obtain ⟨k,hk,hc⟩ := instruction h
  unfold Instruction at hc
  obtain ⟨u,s,n,rfl,rfl,rfl,hp⟩ := hc
  exact ⟨u,s,n,rfl,rfl,hk,hp⟩

end Stitch.Tape
