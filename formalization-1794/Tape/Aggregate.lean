import Tape.Tag
import Tape.Vector
import Tape.Sum

namespace Stitch.Tape
open Fixed Stitch.Uniform

variable {d : ℕ}

theorem total_ok (ih : Reads d) : Tagged (d+1) .total := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ (n : ℕ) (a : Fin n → Code), c z = Code.total n a := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h ⊢
  choose n a he using hc
  have h : P E (fun z => Code.unary (n z) ++
      Code.pack (fun i => (a z i).encode) ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  obtain ⟨hn,hu⟩ := h.unary
  have hd' (z : X) : ∀ i, Shallow d (a z i) := by
    have h' := hd z
    rwa [he,Shallow] at h'
  obtain ⟨hv,hr⟩ := ih.vec (x := x) (c := a) ha hn hu hd'
  exact ⟨(QA.sum (a := fun z i => (a z i).eval (slots (x z))) hn hv).congr
    (fun z => by rw [he,Code.eval]),hr⟩

theorem best_ok (ih : Reads d) : Tagged (d+1) .best := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ (n : ℕ) (hn : NeZero n) (k : Fin n) (a : Fin n → Code),
      c z = @Code.best n hn k a := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h
    exact ⟨_,inferInstance,_,_,rfl⟩
  choose n hne k a he using hc
  let inst : ∀ z, NeZero (n z) := hne
  have h : P E (fun z => Code.unary (n z) ++ Code.seed (k z) ++
      Code.pack (fun i => (a z i).encode) ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  obtain ⟨hn,hu⟩ := h.unary
  have hw : U E (fun z => (Code.seed (k z)).length) :=
    (hn.add (U.const 1)).congr (fun z => (Code.length_seed _).symm)
  have hd' (z : X) : ∀ i, Shallow d (a z i) := by
    have h' := hd z
    rwa [he,Shallow] at h'
  obtain ⟨hv,hr⟩ := ih.vec (x := x) (c := a) ha hn (hu.split hw).2 hd'
  exact ⟨(QA.best (a := fun z i => (a z i).eval (slots (x z))) hn hv).congr
    (fun z => by rw [he,Code.eval]),hr⟩

end Stitch.Tape
