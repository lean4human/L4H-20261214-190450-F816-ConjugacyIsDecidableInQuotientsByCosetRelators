import Target
import CosetConjugacy

open CosetConjugacy

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro hyp
  have deciders (S : Set ℕ) :
      ∃ a : Algorithms, ∀ i : ℕ, a.1 (probe i, []) = true ↔ i ∈ S := by
    obtain ⟨f, hf, htest⟩ :=
      hyp 1 3 (by decide) H H (MulEquiv.refl H) H_index H_index (Equiv.refl Base)
        rfl (fun _ _ => rfl) transversal transverses (relators S)
    refine ⟨⟨f, hf⟩, fun i => ?_⟩
    have hspec : f (probe i, []) = true ↔
        ∃ q : Words ⧸ N S,
          q * QuotientGroup.mk' (N S) (eval (probe i)) * q⁻¹ = 1 := by
      have hprobe := htest (probe i) []
      change f (probe i, []) = true ↔
        ∃ q : Words ⧸ N S, q * QuotientGroup.mk' (N S) (eval (probe i)) * q⁻¹ =
          QuotientGroup.mk' (N S) (eval []) at hprobe
      rw [show eval [] = 1 from rfl, map_one] at hprobe
      exact hprobe
    rw [hspec, ← probe_detects S i]
    constructor
    · rintro ⟨q, h⟩
      have hh := congrArg (fun x => q⁻¹ * x * q) h
      simpa [mul_assoc] using hh
    · intro h
      exact ⟨1, by simp [h]⟩
  choose alg halg using deciders
  have hinj : Function.Injective alg := by
    intro S T he
    ext i
    rw [← halg S i, ← halg T i, he]
  let countableSets : Countable (Set ℕ) := Function.Injective.countable hinj
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  let D : Set ℕ := {i | i ∉ f i}
  obtain ⟨i, hi⟩ := hf D
  have hdiag : i ∈ f i ↔ i ∉ f i := by
    calc
      i ∈ f i ↔ i ∈ D := by rw [hi]
      _ ↔ i ∉ f i := Iff.rfl
  exact not_iff_self hdiag.symm
