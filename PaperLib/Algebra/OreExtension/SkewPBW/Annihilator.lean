module

public import PaperLib.Algebra.OreExtension.SkewPBW.Compatibility
public import PaperLib.RingTheory.Idempotents.Baer
public import PaperLib.RingTheory.Nilpotent.ReducedHierarchy

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Skew PBW Extensions: Baer, p.p., and p.q.-Baer Transfer Theorems

Transfer of the Baer, right/left p.p., and right/left p.q.-Baer properties from the base ring `R`
to a skew Poincaré–Birkhoff–Witt extension `SkewPBWExtension R A n`, together with reducedness of
abelian p.p. rings, formalized under standard Lean axioms.

## Main declarations

- `Ring.IsRightPP.isReduced_of_isIdempotentCentral`,
  `Ring.IsLeftPP.isReduced_of_isIdempotentCentral`: every abelian right or left p.p. ring is
  reduced.
- `SkewPBWExtension.IsSigmaDeltaCompatible.isSigmaRigid_of_isReduced`: over a reduced ring,
  `(Σ, Δ)`-compatibility implies `Σ`-rigidity.
- `SkewPBWExtension.IsSigmaDeltaCompatible.isBaer`: transfer of the Baer property under
  `(Σ, Δ)`-compatibility and condition `(SA1)`.
- `SkewPBWExtension.IsSigmaDeltaCompatible.isRightPP_of_isSA1`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.isLeftPP_of_isSA1`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.isRightPP_of_isIdempotentCentral`,
  `SkewPBWExtension.IsSigmaDeltaCompatible.isLeftPP_of_isIdempotentCentral`: transfer of right and
  left p.p. over abelian rings under `(Σ, Δ)`-compatibility.
- `SkewPBWExtension.IsBijective.isRightPQBaer`, `SkewPBWExtension.IsBijective.isLeftPQBaer`:
  transfer of right and left p.q.-Baer for bijective `(Σ, Δ)`-compatible skew PBW extensions.

## References

* Karol Herrera, Sebastián Higuera, Andrés Rubiano, *On the annihilator condition for skew PBW
  extensions*, arXiv:2509.09220 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Ring

private theorem mem_ideal_span_singleton_iff_mul_eq_self {R : Type*} [Ring R] {e : R}
    (he : IsIdempotentElem e) {x : R} :
    x ∈ (Ideal.span ({e} : Set R) : Ideal R) ↔ x * e = x := by
  rw [Ideal.mem_span_singleton']
  exact ⟨fun ⟨r, hr⟩ ↦ by rw [← hr, mul_assoc, he.eq], fun h ↦ ⟨x, h⟩⟩

private theorem isReduced_of_sq_eq_zero {R : Type*} [Ring R] (hsq : ∀ x : R, x * x = 0 → x = 0) :
    IsReduced R := by
  refine ⟨fun a ⟨m, hm⟩ ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · have h01 : (1 : R) = 0 := by simpa using hm
      calc
        a = a * 1 := (mul_one a).symm
        _ = 0 := by rw [h01, mul_zero]
    · simpa using hm
    · have hpow : a ^ (m + 1) * a ^ (m + 1) = 0 := by
        rw [← pow_add, show m + 1 + (m + 1) = m + 2 + m by omega, pow_add, hm, zero_mul]
      exact ih (m + 1) (Nat.lt_succ_self _) (hsq (a ^ (m + 1)) hpow)

/-- Every abelian (`Ring.IsIdempotentCentral`) right p.p. ring is reduced. -/
theorem IsRightPP.isReduced_of_isIdempotentCentral {R : Type*} [Ring R] [IsRightPP R]
    [IsIdempotentCentral R] : IsReduced R := by
  refine isReduced_of_sq_eq_zero fun x hx ↦ ?_
  obtain ⟨e, he, hre⟩ := IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton x
  have hex : e * x = x := (mem_span_singleton_op_iff_mul_eq_self he).mp
    (hre ▸ mem_rightAnnihilator.mpr fun _ ha ↦ by simpa [Set.mem_singleton_iff.mp ha] using hx)
  have hxe : x * e = 0 :=
    mem_rightAnnihilator.mp (hre.symm ▸ Submodule.subset_span (Set.mem_singleton e)) x rfl
  rw [← hex, (IsIdempotentCentral.commute_of_isIdempotentElem he x).eq, hxe]

/-- Every abelian (`Ring.IsIdempotentCentral`) left p.p. ring is reduced. -/
theorem IsLeftPP.isReduced_of_isIdempotentCentral {R : Type*} [Ring R] [IsLeftPP R]
    [IsIdempotentCentral R] : IsReduced R := by
  refine isReduced_of_sq_eq_zero fun x hx ↦ ?_
  obtain ⟨e, he, hle⟩ := IsLeftPP.exists_isIdempotentElem_leftAnnihilator_singleton x
  have hxe : x * e = x := (mem_ideal_span_singleton_iff_mul_eq_self he).mp
    (hle ▸ mem_leftAnnihilator.mpr fun _ ha ↦ by simpa [Set.mem_singleton_iff.mp ha] using hx)
  have hex : e * x = 0 :=
    mem_leftAnnihilator.mp (hle.symm ▸ Ideal.subset_span (Set.mem_singleton e)) x rfl
  rw [← hxe, ← (IsIdempotentCentral.commute_of_isIdempotentElem he x).eq, hex]

end Ring

namespace SkewPBWExtension

open Ring

universe u v

variable {R : Type u} {A : Type v} [Ring R] [Ring A] {n : ℕ}

/-- Over a reduced ring `R`, every `(Σ, Δ)`-compatible skew PBW extension is `Σ`-rigid. -/
theorem IsSigmaDeltaCompatible.isSigmaRigid_of_isReduced {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) [IsReduced R] : E.IsSigmaRigid := by
  rw [isSigmaRigid_iff]
  have hSigma := ((isSigmaDeltaCompatible_iff E).mp hE).1
  intro a α ha
  have haa : a * a = 0 := ((isSigmaCompatible_iff E).mp hSigma a a α).mp ha
  exact IsReduced.eq_zero a ⟨2, by rw [sq, haa]⟩

/-- **Reyes–Suárez (2018) Theorem 4.2**: if `R` is a Baer ring and `E` is `(Σ, Δ)`-compatible and
satisfies `(SA1)`, then `A` is a Baer ring. -/
theorem IsSigmaDeltaCompatible.isBaer {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1) [IsBaer R] : IsBaer A := by
  rw [isBaer_iff]
  intro S hS
  let C_S : Set R := {r : R | ∃ f ∈ S, ∃ α : Fin n → ℕ, E.coeff f α = r}
  obtain ⟨f₀, hf₀⟩ := hS
  have hCS : C_S.Nonempty := ⟨E.coeff f₀ 0, f₀, hf₀, 0, rfl⟩
  obtain ⟨e, he, hre⟩ := IsBaer.exists_isIdempotentElem_rightAnnihilator C_S hCS
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)]
    refine E.ext_coeff fun β ↦ ?_
    rw [coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hgβ : E.coeff g β ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
      rw [← hre, mem_rightAnnihilator]
      rintro r ⟨f, hfS, α, rfl⟩
      exact (isSA1_iff E).mp hSA1 f g (mem_rightAnnihilator.mp hg f hfS) α β
    exact (mem_span_singleton_op_iff_mul_eq_self he).mp hgβ
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_rightAnnihilator]
    intro f hfS
    have hfe : f * E.toRingHom e = 0 := by
      refine (E.coeff_eq_zero_iff _).mp (Finsupp.ext fun α ↦ ?_)
      rw [hE.coeff_mul_toRingHom_of_isIdempotentElem he f α, zero_apply]
      have he_ann : e ∈ rightAnnihilator C_S :=
        hre.symm ▸ Submodule.subset_span (Set.mem_singleton e)
      exact mem_rightAnnihilator.mp he_ann (E.coeff f α) ⟨f, hfS, α, rfl⟩
    rw [← hg, ← mul_assoc, hfe, zero_mul]

/-- **Reyes–Suárez (2018) Theorem 4.7 (right)**: if `R` is an abelian right p.p. ring and `E` is
`(Σ, Δ)`-compatible and satisfies `(SA1)`, then `A` is a right p.p. ring. -/
theorem IsSigmaDeltaCompatible.isRightPP_of_isSA1 {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1) [IsIdempotentCentral R] [IsRightPP R] :
    IsRightPP A := by
  classical
  rw [isRightPP_iff]
  intro f
  let pick : R → R :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose
  have hpick_idem : ∀ a : R, IsIdempotentElem (pick a) :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose_spec.1
  have hpick_eq : ∀ a : R, rightAnnihilator {a} = Submodule.span Rᵐᵒᵖ {pick a} :=
    fun a ↦ (IsRightPP.exists_isIdempotentElem_rightAnnihilator_singleton a).choose_spec.2
  have hpick_sc : ∀ a : R, IsLeftSemicentral (pick a) :=
    fun a ↦ (isLeftSemicentral_iff_isIdempotentElem).mpr (hpick_idem a)
  let es : List R := (E.coeff f).support.toList.map (fun α ↦ pick (E.coeff f α))
  have hes : ∀ u ∈ es, IsLeftSemicentral u := by
    intro u hu
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    exact hpick_sc (E.coeff f α)
  let e : R := es.prod
  have he_sc : IsLeftSemicentral e := IsLeftSemicentral.list_prod hes
  have he : IsIdempotentElem e := he_sc.isIdempotentElem
  have hinf : (⨅ u ∈ es, Submodule.span Rᵐᵒᵖ ({u} : Set R)) = Submodule.span Rᵐᵒᵖ {e} :=
    IsLeftSemicentral.iInf_span_op_list hes
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)]
    refine E.ext_coeff fun β ↦ ?_
    rw [coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hgβ : E.coeff g β ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
      rw [← hinf, Submodule.mem_iInf]
      intro u
      rw [Submodule.mem_iInf]
      intro hu
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
      rw [← hpick_eq (E.coeff f α), mem_rightAnnihilator]
      rintro _ rfl
      exact (isSA1_iff E).mp hSA1 f g (mem_rightAnnihilator.mp hg f rfl) α β
    exact (mem_span_singleton_op_iff_mul_eq_self he).mp hgβ
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_rightAnnihilator]
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hfe : f * E.toRingHom e = 0 := by
      refine (E.coeff_eq_zero_iff _).mp (Finsupp.ext fun α ↦ ?_)
      rw [hE.coeff_mul_toRingHom_of_isIdempotentElem he f α, zero_apply]
      by_cases hα : α ∈ (E.coeff f).support
      · have he_mem : e ∈ rightAnnihilator {E.coeff f α} := by
          rw [hpick_eq (E.coeff f α)]
          have hsub : Submodule.span Rᵐᵒᵖ ({e} : Set R) ≤
              Submodule.span Rᵐᵒᵖ ({pick (E.coeff f α)} : Set R) := by
            rw [← hinf]
            exact iInf₂_le (pick (E.coeff f α))
              (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩)
          exact hsub (Submodule.subset_span (Set.mem_singleton e))
        exact mem_rightAnnihilator.mp he_mem (E.coeff f α) rfl
      · simp only [Finsupp.mem_support_iff, not_not] at hα
        rw [hα, zero_mul]
    rw [← hg, ← mul_assoc, hfe, zero_mul]

/-- **Reyes–Suárez (2018) Theorem 4.7 (left)**: if `R` is an abelian left p.p. ring and `E` is
`(Σ, Δ)`-compatible and satisfies `(SA1)`, then `A` is a left p.p. ring. -/
theorem IsSigmaDeltaCompatible.isLeftPP_of_isSA1 {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) (hSA1 : E.IsSA1) [IsIdempotentCentral R] [IsLeftPP R] :
    IsLeftPP A := by
  classical
  rw [isLeftPP_iff]
  intro f
  let pick : R → R := fun a ↦ (IsLeftPP.exists_isIdempotentElem_leftAnnihilator_singleton a).choose
  have hpick_idem : ∀ a : R, IsIdempotentElem (pick a) :=
    fun a ↦ (IsLeftPP.exists_isIdempotentElem_leftAnnihilator_singleton a).choose_spec.1
  have hpick_eq : ∀ a : R, leftAnnihilator {a} = Ideal.span {pick a} :=
    fun a ↦ (IsLeftPP.exists_isIdempotentElem_leftAnnihilator_singleton a).choose_spec.2
  have hpick_sc : ∀ a : R, IsRightSemicentral (pick a) :=
    fun a ↦ (isRightSemicentral_iff_isIdempotentElem).mpr (hpick_idem a)
  let es : List R := (E.coeff f).support.toList.map (fun α ↦ pick (E.coeff f α))
  have hes : ∀ u ∈ es, IsRightSemicentral u := by
    intro u hu
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    exact hpick_sc (E.coeff f α)
  let e : R := es.prod
  have he_sc : IsRightSemicentral e := IsRightSemicentral.list_prod hes
  have he : IsIdempotentElem e := he_sc.isIdempotentElem
  have hinf : (⨅ u ∈ es, (Ideal.span {u} : Ideal R)) = Ideal.span {e} :=
    IsRightSemicentral.iInf_span_list hes
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_ideal_span_singleton_iff_mul_eq_self (he.map E.toRingHom)]
    refine E.ext_coeff fun β ↦ ?_
    rw [hE.coeff_mul_toRingHom_of_isIdempotentElem he g β]
    have hgβ : E.coeff g β ∈ (Ideal.span ({e} : Set R) : Ideal R) := by
      rw [← hinf, Ideal.mem_iInf]
      intro u
      rw [Ideal.mem_iInf]
      intro hu
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
      rw [← hpick_eq (E.coeff f α), mem_leftAnnihilator]
      rintro _ rfl
      exact (isSA1_iff E).mp hSA1 g f (mem_leftAnnihilator.mp hg f rfl) β α
    exact (mem_ideal_span_singleton_iff_mul_eq_self he).mp hgβ
  · rw [mem_ideal_span_singleton_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_leftAnnihilator]
    rintro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have hef : E.toRingHom e * f = 0 := by
      refine (E.coeff_eq_zero_iff _).mp (Finsupp.ext fun α ↦ ?_)
      rw [coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        zero_apply]
      by_cases hα : α ∈ (E.coeff f).support
      · have he_mem : e ∈ leftAnnihilator {E.coeff f α} := by
          rw [hpick_eq (E.coeff f α)]
          have hsub : (Ideal.span ({e} : Set R) : Ideal R) ≤
              (Ideal.span ({pick (E.coeff f α)} : Set R) : Ideal R) := by
            rw [← hinf]
            exact iInf₂_le (pick (E.coeff f α))
              (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩)
          exact hsub (Ideal.subset_span (Set.mem_singleton e))
        exact mem_leftAnnihilator.mp he_mem (E.coeff f α) rfl
      · simp only [Finsupp.mem_support_iff, not_not] at hα
        rw [hα, mul_zero]
    rw [← hg, mul_assoc, hef, mul_zero]

/-- If `R` is an abelian right p.p. ring and `E` is `(Σ, Δ)`-compatible, then `A` is a right
p.p. ring (deducing reducedness, `Σ`-rigidity, and `(SA1)` automatically). -/
theorem IsSigmaDeltaCompatible.isRightPP_of_isIdempotentCentral {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) [IsIdempotentCentral R] [IsRightPP R] : IsRightPP A := by
  let _ : IsReduced R := IsRightPP.isReduced_of_isIdempotentCentral
  exact hE.isRightPP_of_isSA1 (hE.isSigmaRigid_of_isReduced.isSA1)

/-- If `R` is an abelian left p.p. ring and `E` is `(Σ, Δ)`-compatible, then `A` is a left
p.p. ring (deducing reducedness, `Σ`-rigidity, and `(SA1)` automatically). -/
theorem IsSigmaDeltaCompatible.isLeftPP_of_isIdempotentCentral {E : SkewPBWExtension R A n}
    (hE : E.IsSigmaDeltaCompatible) [IsIdempotentCentral R] [IsLeftPP R] : IsLeftPP A := by
  let _ : IsReduced R := IsLeftPP.isReduced_of_isIdempotentCentral
  exact hE.isLeftPP_of_isSA1 (hE.isSigmaRigid_of_isReduced.isSA1)

private theorem pqBaer_right_coeff_sum_eq_zero (E : SkewPBWExtension R A n)
    (hE : E.IsSigmaDeltaCompatible) {f g : A} (hfg : ∀ q : A, f * q * g = 0)
    (s : R) (γ : Fin n → ℕ)
    (hgt : ∀ α β : Fin n → ℕ, grLexLT γ (α + β) → ∀ r : R, E.coeff f α * r * E.coeff g β = 0) :
    ∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
      (if α' + β' = γ then
        E.coeff f α' * E.sigmaPow α' (s * E.coeff g β') * E.monomialMulLeadCoeff α' β'
      else 0) = 0 := by
  have hprod : f * E.toRingHom s * g = 0 := hfg (E.toRingHom s)
  have hfg_exp : (∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
      E.toRingHom (E.coeff f α') * E.monomial α' * E.toRingHom (s * E.coeff g β') *
        E.monomial β') = 0 := by
    have hf_eq := (E.sum_monomial_eq f).symm
    have hg_eq := (E.sum_monomial_eq g).symm
    rw [Finsupp.sum] at hf_eq hg_eq
    calc
      (∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
          E.toRingHom (E.coeff f α') * E.monomial α' * E.toRingHom (s * E.coeff g β') *
            E.monomial β')
          = (∑ α' ∈ (E.coeff f).support, E.toRingHom (E.coeff f α') * E.monomial α') *
              (E.toRingHom s *
                ∑ β' ∈ (E.coeff g).support, E.toRingHom (E.coeff g β') * E.monomial β') := by
            rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun β' _ ↦ by simp only [map_mul, mul_assoc]
      _ = f * (E.toRingHom s * g) := by rw [← hf_eq, ← hg_eq]
      _ = f * E.toRingHom s * g := by rw [mul_assoc]
      _ = 0 := hprod
  let ev : A →+ R :=
    { toFun := fun x ↦ E.coeff x γ, map_zero' := by simp, map_add' := fun x y ↦ by simp }
  have hev := congr_arg ev hfg_exp
  rw [map_zero, map_sum] at hev
  simp_rw [map_sum] at hev
  refine (Finset.sum_congr rfl fun α' _ ↦ Finset.sum_congr rfl fun β' _ ↦ ?_).trans hev
  rcases grLexLT_trichotomous γ (α' + β') with hlt | heq | hlt
  · have hne : α' + β' ≠ γ := fun h ↦ grLexLT_irrefl γ (h ▸ hlt)
    simp only [hne, ↓reduceIte]
    change 0 = E.coeff (E.toRingHom (E.coeff f α') * E.monomial α' *
      E.toRingHom (s * E.coeff g β') * E.monomial β') γ
    have hmul0 : E.coeff f α' * (s * E.coeff g β') = 0 := by
      simpa [mul_assoc] using hgt α' β' hlt s
    rw [hE.word_mul_eq_zero hmul0, coeff_zero, zero_apply]
  · exact (E.coeff_four_mul_of_le (E.coeff f α') (s * E.coeff g β') (by rw [← heq])).symm
  · exact (E.coeff_four_mul_of_le (E.coeff f α') (s * E.coeff g β')
      (totalDeg_le_of_grLexLT hlt)).symm

private theorem pqBaer_left_coeff_sum_eq_zero (E : SkewPBWExtension R A n)
    (hE : E.IsSigmaDeltaCompatible) {f g : A} (hfg : ∀ p : A, g * p * f = 0)
    (s : R) (γ : Fin n → ℕ)
    (hgt : ∀ β α : Fin n → ℕ, grLexLT γ (β + α) → ∀ r : R, E.coeff g β * r * E.coeff f α = 0) :
    ∑ β' ∈ (E.coeff g).support, ∑ α' ∈ (E.coeff f).support,
      (if β' + α' = γ then
        E.coeff g β' * E.sigmaPow β' (s * E.coeff f α') * E.monomialMulLeadCoeff β' α'
      else 0) = 0 := by
  have hprod : g * E.toRingHom s * f = 0 := hfg (E.toRingHom s)
  have hgf_exp : (∑ β' ∈ (E.coeff g).support, ∑ α' ∈ (E.coeff f).support,
      E.toRingHom (E.coeff g β') * E.monomial β' * E.toRingHom (s * E.coeff f α') *
        E.monomial α') = 0 := by
    have hg_eq := (E.sum_monomial_eq g).symm
    have hf_eq := (E.sum_monomial_eq f).symm
    rw [Finsupp.sum] at hg_eq hf_eq
    calc
      (∑ β' ∈ (E.coeff g).support, ∑ α' ∈ (E.coeff f).support,
          E.toRingHom (E.coeff g β') * E.monomial β' * E.toRingHom (s * E.coeff f α') *
            E.monomial α')
          = (∑ β' ∈ (E.coeff g).support, E.toRingHom (E.coeff g β') * E.monomial β') *
              (E.toRingHom s *
                ∑ α' ∈ (E.coeff f).support, E.toRingHom (E.coeff f α') * E.monomial α') := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun β' _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun α' _ ↦ by simp only [map_mul, mul_assoc]
      _ = g * (E.toRingHom s * f) := by rw [← hg_eq, ← hf_eq]
      _ = g * E.toRingHom s * f := by rw [mul_assoc]
      _ = 0 := hprod
  let ev : A →+ R :=
    { toFun := fun x ↦ E.coeff x γ, map_zero' := by simp, map_add' := fun x y ↦ by simp }
  have hev := congr_arg ev hgf_exp
  rw [map_zero, map_sum] at hev
  simp_rw [map_sum] at hev
  refine (Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_).trans hev
  rcases grLexLT_trichotomous γ (β' + α') with hlt | heq | hlt
  · have hne : β' + α' ≠ γ := fun h ↦ grLexLT_irrefl γ (h ▸ hlt)
    simp only [hne, ↓reduceIte]
    change 0 = E.coeff (E.toRingHom (E.coeff g β') * E.monomial β' *
      E.toRingHom (s * E.coeff f α') * E.monomial α') γ
    have hmul0 : E.coeff g β' * (s * E.coeff f α') = 0 := by
      simpa [mul_assoc] using hgt β' α' hlt s
    rw [hE.word_mul_eq_zero hmul0, coeff_zero, zero_apply]
  · exact (E.coeff_four_mul_of_le (E.coeff g β') (s * E.coeff f α') (by rw [← heq])).symm
  · exact (E.coeff_four_mul_of_le (E.coeff g β') (s * E.coeff f α')
      (totalDeg_le_of_grLexLT hlt)).symm

/-- **Reyes–Suárez (2018) Theorem 4.15 (right)**: if `R` is a right p.q.-Baer ring and `E` is a
bijective `(Σ, Δ)`-compatible skew PBW extension, then `A` is a right p.q.-Baer ring. -/
theorem IsBijective.isRightPQBaer {E : SkewPBWExtension R A n} (hBij : E.IsBijective)
    (hE : E.IsSigmaDeltaCompatible) [IsRightPQBaer R] : IsRightPQBaer A := by
  classical
  have hSigma := ((isSigmaDeltaCompatible_iff E).mp hE).1
  rw [isRightPQBaer_iff]
  intro f
  let pick : R → R := fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose
  have hpick_sc : ∀ a : R, IsLeftSemicentral (pick a) :=
    fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose_spec.1
  have hpick_eq : ∀ a : R,
      rightAnnihilator (Submodule.span Rᵐᵒᵖ {a} : Set R) = Submodule.span Rᵐᵒᵖ {pick a} :=
    fun a ↦ (IsRightPQBaer.exists_isLeftSemicentral a).choose_spec.2
  let es : List R := (E.coeff f).support.toList.map (fun α ↦ pick (E.coeff f α))
  have hes : ∀ u ∈ es, IsLeftSemicentral u := by
    intro u hu
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    exact hpick_sc (E.coeff f α)
  let e : R := es.prod
  have he_sc : IsLeftSemicentral e := IsLeftSemicentral.list_prod hes
  have he : IsIdempotentElem e := he_sc.isIdempotentElem
  have hinf : (⨅ u ∈ es, Submodule.span Rᵐᵒᵖ ({u} : Set R)) = Submodule.span Rᵐᵒᵖ {e} :=
    IsLeftSemicentral.iInf_span_op_list hes
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)]
    have hfg : ∀ q : A, f * q * g = 0 := fun q ↦
      mem_rightAnnihilator.mp hg (f * q) (Submodule.smul_mem _ (MulOpposite.op q)
        (Submodule.subset_span (Set.mem_singleton f)))
    have hcoeffs : ∀ α β : Fin n → ℕ, ∀ r : R, E.coeff f α * r * E.coeff g β = 0 := by
      let D : ℕ := E.degree f + E.degree g
      let Box := {γ : Fin n → ℕ // totalDeg γ ≤ D}
      have hfin : Finite Box := by
        refine Finite.of_injective (fun (γ : Box) (i : Fin n) ↦
          (⟨γ.val i, Nat.lt_succ_of_le (Nat.le_trans (by
            rw [totalDeg_def]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) γ.property)⟩ :
              Fin (D + 1))) ?_
        intro x y hxy
        ext i
        exact Fin.val_eq_of_eq (congr_fun hxy i)
      let rel : Box → Box → Prop := fun x y ↦ grLexLT y.val x.val
      have hwf : WellFounded rel := @Finite.wellFounded_of_trans_of_irrefl Box hfin rel
        ⟨fun _ _ _ h1 h2 ↦ grLexLT_trans h2 h1⟩ ⟨fun x ↦ grLexLT_irrefl x.val⟩
      have hout : ∀ α β : Fin n → ℕ, D < totalDeg (α + β) → ∀ r : R,
          E.coeff f α * r * E.coeff g β = 0 := by
        intro α β hlt r
        rw [totalDeg_add] at hlt
        by_cases hf : E.degree f < totalDeg α
        · rw [E.coeff_eq_zero_of_degree_lt hf, zero_mul, zero_mul]
        · rw [E.coeff_eq_zero_of_degree_lt (by omega : E.degree g < totalDeg β), mul_zero]
      have hbox : ∀ γ : Box, ∀ α β : Fin n → ℕ, α + β = γ.val → ∀ r : R,
          E.coeff f α * r * E.coeff g β = 0 := by
        intro γ
        induction γ using hwf.induction with
        | h γ ihγ =>
          have hgt : ∀ α β : Fin n → ℕ, grLexLT γ.val (α + β) → ∀ r : R,
              E.coeff f α * r * E.coeff g β = 0 := by
            intro α β hlt r
            by_cases hle : totalDeg (α + β) ≤ D
            · exact ihγ ⟨α + β, hle⟩ hlt α β rfl r
            · exact hout α β (lt_of_not_ge hle) r
          have hinner : ∀ α : Box, ∀ β : Fin n → ℕ, α.val + β = γ.val → ∀ r : R,
              E.coeff f α.val * r * E.coeff g β = 0 := by
            intro α
            induction α using hwf.induction with
            | h α ihα =>
              intro β hsum
              by_cases hαs : α.val ∈ (E.coeff f).support
              · by_cases hβs : β ∈ (E.coeff g).support
                · let eα : R := pick (E.coeff f α.val)
                  have heα : IsIdempotentElem eα := (hpick_sc (E.coeff f α.val)).isIdempotentElem
                  let g₁ : A := E.toRingHom (1 - eα) * g
                  have hfg₁ : ∀ q : A, f * q * g₁ = 0 := fun q ↦ by
                    rw [← mul_assoc]
                    simpa [g₁, mul_assoc] using hfg (q * E.toRingHom (1 - eα))
                  have hgt₁ : ∀ α' β' : Fin n → ℕ, grLexLT γ.val (α' + β') → ∀ r : R,
                      E.coeff f α' * r * E.coeff g₁ β' = 0 := fun α' β' hlt r ↦ by
                    simp only [g₁, coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply,
                      smul_eq_mul, ← mul_assoc]
                    simpa [mul_assoc] using hgt α' β' hlt (r * (1 - eα))
                  have hterm0 : ∀ s : R,
                      E.coeff f α.val * E.sigmaPow α.val (s * E.coeff g₁ β) *
                        E.monomialMulLeadCoeff α.val β = 0 := fun s ↦ by
                    have hsum_eq := E.pqBaer_right_coeff_sum_eq_zero hE hfg₁ s γ.val hgt₁
                    have hg₁_supp : (E.coeff g₁).support ⊆ (E.coeff g).support := by
                      intro β' hβ'
                      simp only [g₁, coeff_mul_toRingHom_left] at hβ'
                      exact Finsupp.support_smul hβ'
                    have hsum_eq' : ∑ α' ∈ (E.coeff f).support, ∑ β' ∈ (E.coeff g).support,
                        (if α' + β' = γ.val then
                          E.coeff f α' * E.sigmaPow α' (s * E.coeff g₁ β') *
                            E.monomialMulLeadCoeff α' β'
                        else 0) = 0 := by
                      refine (Finset.sum_congr rfl fun α' _ ↦
                        (Finset.sum_subset hg₁_supp fun β' _ hnot ↦ ?_).symm).trans hsum_eq
                      simp only [Finsupp.mem_support_iff, not_not] at hnot
                      split_ifs <;> simp [hnot]
                    rw [Finset.sum_eq_single α.val _ (fun hn ↦ absurd hαs hn),
                      Finset.sum_eq_single β _ (fun hn ↦ absurd hβs hn)] at hsum_eq'
                    · simpa [hsum] using hsum_eq'
                    · intro β' _ hβ'ne
                      by_cases hsum' : α.val + β' = γ.val
                      · exfalso
                        apply hβ'ne
                        ext i
                        exact Nat.add_left_cancel (congr_fun (hsum'.trans hsum.symm) i)
                      · simp [hsum']
                    · intro α' _ hα'ne
                      refine Finset.sum_eq_zero fun β' _ ↦ ?_
                      by_cases hsum' : α' + β' = γ.val
                      · simp only [hsum', ↓reduceIte]
                        rcases grLexLT_trichotomous α' α.val with hlt | heq | hlt
                        · have hβlt : grLexLT β β' :=
                            grLexLT_of_add_eq_of_grLexLT (hsum'.trans hsum.symm) hlt
                          have hγlt : grLexLT γ.val (α.val + β') :=
                              hsum ▸ grLexLT_add_left α.val hβlt
                          have hmem : E.coeff g β' ∈ Submodule.span Rᵐᵒᵖ ({eα} : Set R) := by
                            rw [← hpick_eq (E.coeff f α.val), mem_rightAnnihilator]
                            intro x hx
                            obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx
                            rw [MulOpposite.smul_eq_mul_unop]
                            exact hgt α.val β' hγlt q.unop
                          have heq_g := (mem_span_singleton_op_iff_mul_eq_self heα).mp hmem
                          have hg1_zero : E.coeff g₁ β' = 0 := by
                            simp only [g₁, coeff_mul_toRingHom_left, FunLike.coe_smul,
                              Pi.smul_apply, smul_eq_mul, sub_mul, one_mul, heq_g, sub_self]
                          simp [hg1_zero]
                        · exact absurd heq hα'ne
                        · have hmul0 : E.coeff f α' * (s * E.coeff g₁ β') = 0 := by
                            have hih := ihα ⟨α', by
                              have : totalDeg α' + totalDeg β' = totalDeg γ.val := by
                                rw [← totalDeg_add, hsum']
                              omega⟩ hlt β' hsum' (s * (1 - eα))
                            have hg1_c : E.coeff g₁ β' = (1 - eα) * E.coeff g β' := by
                              simp only [g₁, coeff_mul_toRingHom_left, FunLike.coe_smul,
                                Pi.smul_apply, smul_eq_mul]
                            rw [hg1_c]
                            simpa [mul_assoc] using hih
                          rw [hE.mul_sigmaPow_eq_zero hmul0 α', zero_mul]
                      · simp [hsum']
                  have hno_unit : ∀ s : R,
                      E.coeff f α.val * E.sigmaPow α.val (s * E.coeff g₁ β) = 0 := fun s ↦
                    (hBij.isUnit_monomialMulLeadCoeff α.val β).mul_left_eq_zero.mp
                      (hterm0 s)
                  have hg1_ann : E.coeff g₁ β ∈ Submodule.span Rᵐᵒᵖ ({eα} : Set R) := by
                    rw [← hpick_eq (E.coeff f α.val), mem_rightAnnihilator]
                    intro x hx
                    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx
                    rw [MulOpposite.smul_eq_mul_unop, mul_assoc]
                    exact ((isSigmaCompatible_iff E).mp hSigma (E.coeff f α.val)
                      (q.unop * E.coeff g₁ β) α.val).mp (hno_unit q.unop)
                  have heα_g1 : eα * E.coeff g₁ β = E.coeff g₁ β :=
                    (mem_span_singleton_op_iff_mul_eq_self heα).mp hg1_ann
                  have hg1_0 : E.coeff g₁ β = 0 := by
                    have hzero : eα * E.coeff g₁ β = 0 := by
                      simp only [g₁, coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply,
                        smul_eq_mul, ← mul_assoc, mul_sub, mul_one, heα.eq, sub_self, zero_mul]
                    exact heα_g1.symm.trans hzero
                  have hgβ_eq : eα * E.coeff g β = E.coeff g β := by
                    simp only [g₁, coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply,
                      smul_eq_mul, sub_mul, one_mul, sub_eq_zero] at hg1_0
                    exact hg1_0.symm
                  have hgβ_ann : E.coeff g β ∈
                      rightAnnihilator (Submodule.span Rᵐᵒᵖ {E.coeff f α.val} : Set R) := by
                    rw [hpick_eq (E.coeff f α.val), mem_span_singleton_op_iff_mul_eq_self heα]
                    exact hgβ_eq
                  intro r
                  exact mem_rightAnnihilator.mp hgβ_ann (E.coeff f α.val * r)
                    (Submodule.smul_mem _ (MulOpposite.op r)
                      (Submodule.subset_span (Set.mem_singleton _)))
                · simp only [Finsupp.mem_support_iff, not_not] at hβs
                  intro r; rw [hβs, mul_zero]
              · simp only [Finsupp.mem_support_iff, not_not] at hαs
                intro r; rw [hαs, zero_mul, zero_mul]
          intro α β hsum r
          exact hinner ⟨α, by
            have : totalDeg α + totalDeg β = totalDeg γ.val := by rw [← totalDeg_add, hsum]
            omega⟩ β hsum r
      intro α β r
      by_cases hle : totalDeg (α + β) ≤ D
      · exact hbox ⟨α + β, hle⟩ α β rfl r
      · exact hout α β (lt_of_not_ge hle) r
    refine E.ext_coeff fun β ↦ ?_
    rw [coeff_mul_toRingHom_left, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hgβ : E.coeff g β ∈ Submodule.span Rᵐᵒᵖ ({e} : Set R) := by
      rw [← hinf, Submodule.mem_iInf]
      intro u
      rw [Submodule.mem_iInf]
      intro hu
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
      rw [← hpick_eq (E.coeff f α), mem_rightAnnihilator]
      intro x hx
      obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [MulOpposite.smul_eq_mul_unop]
      exact hcoeffs α β q.unop
    exact (mem_span_singleton_op_iff_mul_eq_self he).mp hgβ
  · rw [mem_span_singleton_op_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_rightAnnihilator]
    intro s hs
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hs
    rw [MulOpposite.smul_eq_mul_unop]
    have hfqe : f * q.unop * E.toRingHom e = 0 := by
      have hf_eq := (E.sum_monomial_eq f).symm
      have hq_eq := (E.sum_monomial_eq q.unop).symm
      rw [Finsupp.sum] at hf_eq hq_eq
      rw [hf_eq, hq_eq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have he_ann : e ∈ rightAnnihilator (Submodule.span Rᵐᵒᵖ {E.coeff f α} : Set R) := by
        rw [hpick_eq (E.coeff f α)]
        have hsub : Submodule.span Rᵐᵒᵖ ({e} : Set R) ≤
            Submodule.span Rᵐᵒᵖ ({pick (E.coeff f α)} : Set R) := by
          rw [← hinf]
          exact iInf₂_le (pick (E.coeff f α))
            (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩)
        exact hsub (Submodule.subset_span (Set.mem_singleton e))
      have hmul0 : E.coeff f α * (E.coeff q.unop β * e) = 0 := by
        rw [← mul_assoc]
        exact mem_rightAnnihilator.mp he_ann (E.coeff f α * E.coeff q.unop β)
          (Submodule.smul_mem _ (MulOpposite.op (E.coeff q.unop β))
            (Submodule.subset_span (Set.mem_singleton _)))
      calc
        E.toRingHom (E.coeff f α) * E.monomial α * (E.toRingHom (E.coeff q.unop β) * E.monomial β) *
            E.toRingHom e
            = E.toRingHom (E.coeff f α) * E.monomial α *
                (E.toRingHom (E.coeff q.unop β) * (E.monomial β * E.toRingHom e)) := by
              simp only [mul_assoc]
        _ = E.toRingHom (E.coeff f α) * E.monomial α *
              E.toRingHom (E.coeff q.unop β * e) * E.monomial β := by
            rw [(hE.commute_monomial_toRingHom_of_isIdempotentElem he β).symm.eq, map_mul]
            simp only [mul_assoc]
        _ = 0 := hE.word_mul_eq_zero hmul0 α β
    rw [← hg, ← mul_assoc, hfqe, zero_mul]

/-- **Reyes–Suárez (2018) Theorem 4.15 (left)**: if `R` is a left p.q.-Baer ring and `E` is a
bijective `(Σ, Δ)`-compatible skew PBW extension, then `A` is a left p.q.-Baer ring. -/
theorem IsBijective.isLeftPQBaer {E : SkewPBWExtension R A n} (hBij : E.IsBijective)
    (hE : E.IsSigmaDeltaCompatible) [IsLeftPQBaer R] : IsLeftPQBaer A := by
  classical
  have hSigma := ((isSigmaDeltaCompatible_iff E).mp hE).1
  rw [isLeftPQBaer_iff]
  intro f
  let pick : R → R := fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose
  have hpick_sc : ∀ a : R, IsRightSemicentral (pick a) :=
    fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose_spec.1
  have hpick_eq : ∀ a : R,
      leftAnnihilator ((Ideal.span {a} : Ideal R) : Set R) = Ideal.span {pick a} :=
    fun a ↦ (IsLeftPQBaer.exists_isRightSemicentral a).choose_spec.2
  let es : List R := (E.coeff f).support.toList.map (fun α ↦ pick (E.coeff f α))
  have hes : ∀ u ∈ es, IsRightSemicentral u := by
    intro u hu
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
    exact hpick_sc (E.coeff f α)
  let e : R := es.prod
  have he_sc : IsRightSemicentral e := IsRightSemicentral.list_prod hes
  have he : IsIdempotentElem e := he_sc.isIdempotentElem
  have hinf : (⨅ u ∈ es, (Ideal.span {u} : Ideal R)) = Ideal.span {e} :=
    IsRightSemicentral.iInf_span_list hes
  refine ⟨E.toRingHom e, he.map E.toRingHom, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · rw [mem_ideal_span_singleton_iff_mul_eq_self (he.map E.toRingHom)]
    have hgf : ∀ p : A, g * p * f = 0 := fun p ↦ by
      rw [mul_assoc]
      exact mem_leftAnnihilator.mp hg (p * f) (Ideal.mul_mem_left _ p
        (Ideal.subset_span (Set.mem_singleton f)))
    have hcoeffs : ∀ β α : Fin n → ℕ, ∀ r : R, E.coeff g β * r * E.coeff f α = 0 := by
      let D : ℕ := E.degree g + E.degree f
      let Box := {γ : Fin n → ℕ // totalDeg γ ≤ D}
      have hfin : Finite Box := by
        refine Finite.of_injective (fun (γ : Box) (i : Fin n) ↦
          (⟨γ.val i, Nat.lt_succ_of_le (Nat.le_trans (by
            rw [totalDeg_def]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) γ.property)⟩ :
              Fin (D + 1))) ?_
        intro x y hxy
        ext i
        exact Fin.val_eq_of_eq (congr_fun hxy i)
      let rel : Box → Box → Prop := fun x y ↦ grLexLT y.val x.val
      have hwf : WellFounded rel := @Finite.wellFounded_of_trans_of_irrefl Box hfin rel
        ⟨fun _ _ _ h1 h2 ↦ grLexLT_trans h2 h1⟩ ⟨fun x ↦ grLexLT_irrefl x.val⟩
      have hout : ∀ β α : Fin n → ℕ, D < totalDeg (β + α) → ∀ r : R,
          E.coeff g β * r * E.coeff f α = 0 := by
        intro β α hlt r
        rw [totalDeg_add] at hlt
        by_cases hg0 : E.degree g < totalDeg β
        · rw [E.coeff_eq_zero_of_degree_lt hg0, zero_mul, zero_mul]
        · rw [E.coeff_eq_zero_of_degree_lt (by omega : E.degree f < totalDeg α), mul_zero]
      have hbox : ∀ γ : Box, ∀ α β : Fin n → ℕ, β + α = γ.val → ∀ r : R,
          E.coeff g β * r * E.coeff f α = 0 := by
        intro γ
        induction γ using hwf.induction with
        | h γ ihγ =>
          have hgt : ∀ β α : Fin n → ℕ, grLexLT γ.val (β + α) → ∀ r : R,
              E.coeff g β * r * E.coeff f α = 0 := by
            intro β α hlt r
            by_cases hle : totalDeg (β + α) ≤ D
            · exact ihγ ⟨β + α, hle⟩ hlt α β rfl r
            · exact hout β α (lt_of_not_ge hle) r
          have hinner : ∀ α : Box, ∀ β : Fin n → ℕ, β + α.val = γ.val → ∀ r : R,
              E.coeff g β * r * E.coeff f α.val = 0 := by
            intro α
            induction α using hwf.induction with
            | h α ihα =>
              intro β hsum
              by_cases hβs : β ∈ (E.coeff g).support
              · by_cases hαs : α.val ∈ (E.coeff f).support
                · let eα : R := pick (E.coeff f α.val)
                  have heα : IsIdempotentElem eα := (hpick_sc (E.coeff f α.val)).isIdempotentElem
                  let g₁ : A := g * E.toRingHom (1 - eα)
                  have hgf₁ : ∀ p : A, g₁ * p * f = 0 := fun p ↦ by
                    simpa [g₁, mul_assoc] using hgf (E.toRingHom (1 - eα) * p)
                  have hgt₁ : ∀ β' α' : Fin n → ℕ, grLexLT γ.val (β' + α') → ∀ r : R,
                      E.coeff g₁ β' * r * E.coeff f α' = 0 := fun β' α' hlt r ↦ by
                    rw [hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β', mul_assoc]
                    simpa [mul_assoc] using hgt β' α' hlt ((1 - eα) * r)
                  have hterm0 : ∀ s : R,
                      E.coeff g₁ β * E.sigmaPow β (s * E.coeff f α.val) *
                        E.monomialMulLeadCoeff β α.val = 0 := fun s ↦ by
                    have hsum_eq := E.pqBaer_left_coeff_sum_eq_zero hE hgf₁ s γ.val hgt₁
                    have hg₁_supp : (E.coeff g₁).support ⊆ (E.coeff g).support := by
                      intro β' hβ'
                      rw [Finsupp.mem_support_iff,
                        hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β'] at hβ'
                      exact Finsupp.mem_support_iff.mpr fun h0 ↦ hβ' (by rw [h0, zero_mul])
                    have hsum_eq' : ∑ β' ∈ (E.coeff g).support, ∑ α' ∈ (E.coeff f).support,
                        (if β' + α' = γ.val then
                          E.coeff g₁ β' * E.sigmaPow β' (s * E.coeff f α') *
                            E.monomialMulLeadCoeff β' α'
                        else 0) = 0 := by
                      refine (Finset.sum_subset hg₁_supp fun β' _ hnot ↦ ?_).symm.trans hsum_eq
                      simp only [Finsupp.mem_support_iff, not_not] at hnot
                      refine Finset.sum_eq_zero fun α' _ ↦ ?_
                      split_ifs <;> simp [hnot]
                    rw [Finset.sum_eq_single β _ (fun hn ↦ absurd hβs hn),
                      Finset.sum_eq_single α.val _ (fun hn ↦ absurd hαs hn)] at hsum_eq'
                    · simpa [hsum] using hsum_eq'
                    · intro α' _ hα'ne
                      by_cases hsum' : β + α' = γ.val
                      · exfalso
                        apply hα'ne
                        ext i
                        exact Nat.add_left_cancel (congr_fun (hsum'.trans hsum.symm) i)
                      · simp [hsum']
                    · intro β' _ hβ'ne
                      refine Finset.sum_eq_zero fun α' _ ↦ ?_
                      by_cases hsum' : β' + α' = γ.val
                      · simp only [hsum', ↓reduceIte]
                        rcases grLexLT_trichotomous α' α.val with hlt | heq | hlt
                        · have hβlt : grLexLT β β' := by
                            rw [add_comm β α.val] at hsum
                            rw [add_comm β' α'] at hsum'
                            exact grLexLT_of_add_eq_of_grLexLT (hsum'.trans hsum.symm) hlt
                          have hγlt : grLexLT γ.val (β' + α.val) :=
                            hsum ▸ grLexLT_add_right hβlt α.val
                          have hmem : E.coeff g β' ∈ (Ideal.span ({eα} : Set R) : Ideal R) := by
                            rw [← hpick_eq (E.coeff f α.val), mem_leftAnnihilator]
                            intro x hx
                            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
                            rw [← mul_assoc]
                            exact hgt β' α.val hγlt r
                          have heq_g := (mem_ideal_span_singleton_iff_mul_eq_self heα).mp hmem
                          have hg1_zero : E.coeff g₁ β' = 0 := by
                            rw [hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β',
                              mul_sub, mul_one, heq_g, sub_self]
                          simp [hg1_zero]
                        · subst heq
                          exfalso
                          apply hβ'ne
                          ext i
                          exact Nat.add_right_cancel (congr_fun (hsum'.trans hsum.symm) i)
                        · have hmul0 : E.coeff g₁ β' * (s * E.coeff f α') = 0 := by
                            have hih := ihα ⟨α', by
                              have : totalDeg β' + totalDeg α' = totalDeg γ.val := by
                                rw [← totalDeg_add, hsum']
                              omega⟩ hlt β' hsum' ((1 - eα) * s)
                            rw [hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β']
                            simpa [mul_assoc] using hih
                          rw [hE.mul_sigmaPow_eq_zero hmul0 β', zero_mul]
                      · simp [hsum']
                  have hno_unit : ∀ s : R,
                      E.coeff g₁ β * E.sigmaPow β (s * E.coeff f α.val) = 0 := fun s ↦
                    (hBij.isUnit_monomialMulLeadCoeff β α.val).mul_left_eq_zero.mp
                      (hterm0 s)
                  have hg1_ann : E.coeff g₁ β ∈ (Ideal.span ({eα} : Set R) : Ideal R) := by
                    rw [← hpick_eq (E.coeff f α.val), mem_leftAnnihilator]
                    intro x hx
                    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
                    obtain ⟨s, hs⟩ := (hBij.sigmaPow_bijective β).2 r
                    have hmul_sig : (E.coeff g₁ β * r) * E.sigmaPow β (E.coeff f α.val) = 0 := by
                      rw [← hs, mul_assoc, ← map_mul]
                      exact hno_unit s
                    rw [← mul_assoc]
                    exact ((isSigmaCompatible_iff E).mp hSigma (E.coeff g₁ β * r)
                      (E.coeff f α.val) β).mp hmul_sig
                  have hg1_eα : E.coeff g₁ β * eα = E.coeff g₁ β :=
                    (mem_ideal_span_singleton_iff_mul_eq_self heα).mp hg1_ann
                  have hg1_0 : E.coeff g₁ β = 0 := by
                    have hzero : E.coeff g₁ β * eα = 0 := by
                      rw [hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β, mul_assoc,
                        sub_mul, one_mul, heα.eq, sub_self, mul_zero]
                    exact hg1_eα.symm.trans hzero
                  have hgβ_eq : E.coeff g β * eα = E.coeff g β := by
                    rw [hE.coeff_mul_toRingHom_of_isIdempotentElem heα.one_sub g β, mul_sub,
                      mul_one, sub_eq_zero] at hg1_0
                    exact hg1_0.symm
                  have hgβ_ann : E.coeff g β ∈
                      leftAnnihilator ((Ideal.span {E.coeff f α.val} : Ideal R) : Set R) := by
                    rw [hpick_eq (E.coeff f α.val), mem_ideal_span_singleton_iff_mul_eq_self heα]
                    exact hgβ_eq
                  intro r
                  rw [mul_assoc]
                  exact mem_leftAnnihilator.mp hgβ_ann (r * E.coeff f α.val)
                    (Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton _)))
                · simp only [Finsupp.mem_support_iff, not_not] at hαs
                  intro r; rw [hαs, mul_zero]
              · simp only [Finsupp.mem_support_iff, not_not] at hβs
                intro r; rw [hβs, zero_mul, zero_mul]
          intro α β hsum r
          exact hinner ⟨α, by
            have : totalDeg β + totalDeg α = totalDeg γ.val := by rw [← totalDeg_add, hsum]
            omega⟩ β hsum r
      intro β α r
      by_cases hle : totalDeg (β + α) ≤ D
      · exact hbox ⟨β + α, hle⟩ α β rfl r
      · exact hout β α (lt_of_not_ge hle) r
    refine E.ext_coeff fun β ↦ ?_
    rw [hE.coeff_mul_toRingHom_of_isIdempotentElem he g β]
    have hgβ : E.coeff g β ∈ (Ideal.span ({e} : Set R) : Ideal R) := by
      rw [← hinf, Ideal.mem_iInf]
      intro u
      rw [Ideal.mem_iInf]
      intro hu
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hu
      rw [← hpick_eq (E.coeff f α), mem_leftAnnihilator]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      rw [← mul_assoc]
      exact hcoeffs β α r
    exact (mem_ideal_span_singleton_iff_mul_eq_self he).mp hgβ
  · rw [mem_ideal_span_singleton_iff_mul_eq_self (he.map E.toRingHom)] at hg
    rw [mem_leftAnnihilator]
    intro s hs
    obtain ⟨p, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    have hepf : E.toRingHom e * (p * f) = 0 := by
      have hp_eq := (E.sum_monomial_eq p).symm
      have hf_eq := (E.sum_monomial_eq f).symm
      rw [Finsupp.sum] at hp_eq hf_eq
      rw [hp_eq, hf_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have he_ann : e ∈ leftAnnihilator ((Ideal.span {E.coeff f α} : Ideal R) : Set R) := by
        rw [hpick_eq (E.coeff f α)]
        have hsub : (Ideal.span ({e} : Set R) : Ideal R) ≤
            (Ideal.span ({pick (E.coeff f α)} : Set R) : Ideal R) := by
          rw [← hinf]
          exact iInf₂_le (pick (E.coeff f α))
            (List.mem_map.mpr ⟨α, Finset.mem_toList.mpr hα, rfl⟩)
        exact hsub (Ideal.subset_span (Set.mem_singleton e))
      have hmul0 : e * E.coeff p β * E.coeff f α = 0 := by
        rw [mul_assoc]
        exact mem_leftAnnihilator.mp he_ann (E.coeff p β * E.coeff f α)
          (Ideal.mul_mem_left _ (E.coeff p β) (Ideal.subset_span (Set.mem_singleton _)))
      calc
        E.toRingHom e * (E.toRingHom (E.coeff p β) * E.monomial β *
            (E.toRingHom (E.coeff f α) * E.monomial α))
            = E.toRingHom (e * E.coeff p β) * E.monomial β * E.toRingHom (E.coeff f α) *
                E.monomial α := by
              rw [map_mul]
              simp only [mul_assoc]
        _ = 0 := hE.word_mul_eq_zero hmul0 β α
    rw [← hg, mul_assoc, hepf, mul_zero]

end SkewPBWExtension
