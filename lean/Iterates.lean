import RankTwo

namespace RankTwo

/-- One of the two factors of the first image supplies a witness at every depth. -/
theorem omitted_factor_tower :
    ∃ w : W, (w = posX ∨ w = 2 - 3 * posX * posQ) ∧
      ∀ n : ℕ, (⇑phi)^[n] w ∈ Set.range ((⇑phi)^[n]) ∧
        (⇑phi)^[n] w ∉ Set.range ((⇑phi)^[n + 1]) := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  have inj : Function.Injective phi := phi.toRingHom.injective
  have tower (w : W) (hw : w ∉ Set.range phi) (n : ℕ) :
      (⇑phi)^[n] w ∈ Set.range ((⇑phi)^[n]) ∧
        (⇑phi)^[n] w ∉ Set.range ((⇑phi)^[n + 1]) := by
    refine ⟨⟨w,rfl⟩, ?_⟩
    rintro ⟨v,h⟩
    exact hw ⟨v, inj.iterate n (by simpa only [Function.iterate_succ_apply] using h)⟩
  rcases missing_factor phi phi_x with h | h
  · exact ⟨_, Or.inl rfl, tower _ h⟩
  · exact ⟨_, Or.inr rfl, tower _ h⟩

theorem image_strictly_descends (n : ℕ) :
    Set.range ((⇑phi)^[n+1]) ⊂ Set.range ((⇑phi)^[n]) := by
  obtain ⟨w, _, hw⟩ := omitted_factor_tower
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro _ ⟨v,rfl⟩
    exact ⟨phi v, rfl⟩
  · intro h
    exact (hw n).2 (h.symm ▸ (hw n).1)

end RankTwo
