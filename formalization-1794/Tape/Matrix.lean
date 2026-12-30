import Tape.Tag
import Tape.Vector
import Tape.Gate

namespace Stitch.Tape
open Fixed Stitch.Uniform

theorem lp_ok {d : ℕ} (ih : Reads d) : Tagged (d+1) .lp := by
  intro X E x c t ha hp hd ht
  have hc : ∀ z, ∃ (m n : ℕ) (hm : NeZero m) (hn : NeZero n)
      (p : Option (Fin m ⊕ Fin n)) (a : Fin m → Fin n → Code),
      c z = @Code.lp m n hm hn p a := by
    intro z
    have h := ht z
    cases e : c z <;> rw [e] at h <;> simp [tag] at h
    exact ⟨_,_,inferInstance,inferInstance,_,_,rfl⟩
  choose m n hme hne p a he using hc
  let instM : ∀ z, NeZero (m z) := hme
  let instN : ∀ z, NeZero (n z) := hne
  have h : P E (fun z => Code.unary (m z) ++ Code.unary (n z) ++ Code.projection (p z) ++
      Code.pack (fun i => Code.pack (fun j => (a z i j).encode)) ++ t z) :=
    hp.tail.tail.tail.tail.congr fun z => by rw [he]; rfl
  simp only [List.append_assoc] at h
  obtain ⟨hm,hu⟩ := h.unary
  obtain ⟨hn,hv⟩ := hu.unary
  have hw : U E (fun z => (Code.projection (p z)).length) :=
    (((U.const 3).add hm).add hn).congr (fun _ => (Code.length_projection _).symm)
  have hd' (z : X) : ∀ i j, Shallow d (a z i j) := by
    have h' := hd z
    rwa [he,Shallow] at h'
  obtain ⟨hproj,htab⟩ := hv.split hw
  obtain ⟨hb,hr⟩ := ih.matrix (x := x) (c := a) ha hm hn htab hd'
  have hgate := Q.gate (A := fun z i j => (a z i j).eval (slots (x z)))
    (proj := p) hm hn hb hproj
  exact ⟨hgate.congr (fun z => by rw [he,Code.eval]),hr⟩

end Stitch.Tape
