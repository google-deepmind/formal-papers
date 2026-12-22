module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Chebotarev.ExtensionFamily
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Approximate Artin Holomorphy and Prime Counting in Families of Number Fields

Pointwise effective Chebotarev prime-counting lower bounds for a single extension `K / k` depend
exponentially or subexponentially on `|d_K|` unless one assumes the generalized Riemann hypothesis.
Across dyadic discriminant windows `dyadicDiscrWindow _ Q` of fixed-degree extension families,
Lemke Oliver, Thorner, and Zaman (*Invent. Math.* 235 (2024), 893-971) established an approximate
form of Artin's holomorphy conjecture and log-free zero-density estimates for Artin `L`-functions,
yielding Chebyshev-order lower bounds `π_K(x) ≥ 2 c x / log x` down to polylogarithmic scales
`x ≥ (log |d_K|)^{42 (d!)^2 / ε}` outside at most `O_ε(Q^ε)` exceptional fields for
`0 < ε ≤ 1 / 2`.

This module declares the Lemke Oliver-Thorner-Zaman prime-counting bound as the canonical
megatheorem `NumberField.lemkeOliverThornerZaman_primeCount` and proves its symmetric-group,
prime-degree, and relative degree-one prime-counting `@[megatheorem_corollary]` consequences,
alongside unconditional `d = 1` base-case and `2 ≤ d` threshold-sharpness witnesses proved under
standard Lean axioms.

## Main declarations

* `NumberField.lemkeOliverThornerZaman_primeCount`: megatheorem (Lemke Oliver-Thorner-Zaman,
  Theorem 2.4) giving the prime-counting lower bound on `galoisGroupFamily k Ω d G` when `G = ⊤`
  or `d.Prime ∧ MulAction.IsPretransitive G (Fin d)`, for `0 < ε ≤ 1 / 2`.
* `NumberField.lemkeOliverThornerZaman_primeCount_symmetric` and
  `NumberField.lemkeOliverThornerZaman_primeCount_prime_degree_group`: `@[megatheorem_corollary]`
  specializations to `S_n`-extensions (`2 ≤ n`) and transitive prime-degree extensions.
* `NumberField.lemkeOliverThornerZaman_primeCount_prime_degree`: `@[megatheorem_corollary]` union
  over all transitive subgroups of `S_p`, giving the prime-counting lower bound across all of
  `extFamily k Ω p` in arbitrary ambient fields `Ω / k`.
* `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount`,
  `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount_symmetric`, and
  `NumberField.lemkeOliverThornerZaman_relDegOnePrimeCount_prime_degree`:
  `@[megatheorem_corollary]` relative degree-one prime-counting lower bounds
  `π_{K/k}^{(1)}(x) ≥ c x / log x` across subfamilies `S ⊆ F` for `0 < ε ≤ 1 / 2`.
* `NumberField.dyadicDiscrWindow_extFamily_one_eq_empty_of_abs_discr_le`,
  `NumberField.dyadicDiscrWindow_extFamily_rat_one_eq_empty`,
  `NumberField.primeCount_dyadicDiscrWindow_rat_one`, and
  `NumberField.not_primeCount_lower_bound_bot_rat`: unconditional `d = 1` base-case and `2 ≤ d`
  sharpness witnesses under standard Lean axioms.

## Source correspondence

* R. J. Lemke Oliver, J. Thorner, and A. Zaman, *An approximate form of Artin's holomorphy
  conjecture and non-vanishing of Artin L-functions*, *Invent. Math.* 235 (2024), 893-971,
  proof of Theorem 2.4.

## References

* Peter Koymans, Jesse Thorner, *Bounds for moments of $\ell$-torsion in class groups*,
  arXiv:2309.07204 (2023) (source licensed under CC BY 4.0).
-/

public section

open IntermediateField IsDedekindDomain
open scoped NumberField

namespace NumberField

/-! ### Canonical approximate Artin prime-counting megatheorem -/

section ApproximateArtin

universe u v

/-- **Lemke Oliver-Thorner-Zaman prime-counting lower bound in degree-`d` families**
(R. J. Lemke Oliver, J. Thorner, and A. Zaman, *An approximate form of Artin's holomorphy
conjecture and non-vanishing of Artin L-functions*, *Invent. Math.* 235 (2024), 893-971, proof of
Theorem 2.4).

For every number field `k`, field `L` extending `k`, integer `d ≥ 2`, and subgroup
`G ≤ Equiv.Perm (Fin d)` such that either `G = ⊤` (`S_d`) or `d` is prime and `G` acts
pretransitively on `Fin d`, there exists `c > 0` such that for every `0 < eps ≤ 1 / 2` there
exists `C > 0` with the property that for every `Q ≥ 1`, outside an exceptional subset
`E ⊆ (galoisGroupFamily k L d G)(Q)` of size at most `C · Q^eps`, every
`K ∈ (galoisGroupFamily k L d G)(Q) \ E` satisfies `2 c x / log x ≤ π_K(x)` for all
`x ≥ (log |d_K|)^{42 (d!)^2 / eps}`. -/
megatheorem lemkeOliverThornerZaman_primeCount
    (k : Type u) (L : Type v) [Field k] [NumberField k] [Field L] [Algebra k L]
    (d : ℕ) (hd : 2 ≤ d) (G : Subgroup (Equiv.Perm (Fin d)))
    (hG : G = ⊤ ∨ (d.Prime ∧ MulAction.IsPretransitive G (Fin d))) :
    ∃ c : ℝ, (0 < c ∧ ∀ (eps : ℝ), 0 < eps → eps ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k L d G) Q,
          (E.ncard : ℝ) ≤ C * Q ^ eps ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily k L d G) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (d.factorial : ℝ) ^ 2) / eps) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x)

/-! ### Symmetric-group and prime-degree consequences -/

/-- **Symmetric-group `S_n` specialization** (`G = ⊤`, `2 ≤ n`) of
`lemkeOliverThornerZaman_primeCount`. -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_primeCount_symmetric
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k Ω n ⊤) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily k Ω n ⊤) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (n.factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x :=
  lemkeOliverThornerZaman_primeCount k Ω n hn ⊤ (Or.inl rfl)

/-- **Transitive prime-degree subgroup specialization** (`p.Prime`, `G` pretransitive on `Fin p`)
of `lemkeOliverThornerZaman_primeCount`. -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_primeCount_prime_degree_group
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (p : ℕ) (hp : p.Prime) (G : Subgroup (Equiv.Perm (Fin p)))
    (hG : MulAction.IsPretransitive G (Fin p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k Ω p G) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily k Ω p G) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (p.factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x :=
  lemkeOliverThornerZaman_primeCount k Ω p hp.two_le G (Or.inr ⟨hp, hG⟩)

/-- **Prime-degree full-family prime-counting lower bound** (`extFamily k Ω p` for prime `p`).
Summing `lemkeOliverThornerZaman_primeCount` over the finite nonempty set of pretransitive
subgroups `G ≤ Equiv.Perm (Fin p)` inside `AlgebraicClosure Ω` and pulling back along
`Ω →ₐ[k] AlgebraicClosure Ω` yields the Chebyshev prime-counting lower bound on `extFamily k Ω p`
for *every* ambient field `Ω` extending `k`. -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_primeCount_prime_degree
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (p : ℕ) (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (extFamily k Ω p) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (extFamily k Ω p) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (p.factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x := by
  classical
  let Ωbar : Type v := AlgebraicClosure Ω
  let ι : Ω →ₐ[k] Ωbar := IsScalarTower.toAlgHom k Ω Ωbar
  let _ : Fintype (Subgroup (Equiv.Perm (Fin p))) := Fintype.ofFinite _
  let T : Finset (Subgroup (Equiv.Perm (Fin p))) :=
    Finset.univ.filter fun G ↦ MulAction.IsPretransitive G (Fin p)
  have htop_mem : (⊤ : Subgroup (Equiv.Perm (Fin p))) ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i j ↦
      ⟨⟨Equiv.swap i j, Subgroup.mem_top _⟩, Equiv.swap_apply_left i j⟩⟩⟩
  have hT_ne : T.Nonempty := ⟨⊤, htop_mem⟩
  have hLOTZ_grp : ∀ G : T, ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k Ωbar p G.val) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily k Ωbar p G.val) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (p.factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x := fun G ↦
    lemkeOliverThornerZaman_primeCount_prime_degree_group k Ωbar p hp G.val
      (Finset.mem_filter.mp G.property).2
  choose cG hcG_pos hCG_ex using hLOTZ_grp
  let c : ℝ := T.attach.inf' (Finset.attach_nonempty_iff.mpr hT_ne) cG
  have hc_pos : 0 < c := (Finset.lt_inf'_iff _).mpr fun G _ ↦ hcG_pos G
  refine ⟨c, hc_pos, fun ε hε hε_le ↦ ?_⟩
  choose CG hCG_pos hEG_ex using fun G : T ↦ hCG_ex G ε hε hε_le
  let C : ℝ := ∑ G ∈ T.attach, CG G
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun G _ ↦ hCG_pos G) (Finset.attach_nonempty_iff.mpr hT_ne)
  refine ⟨C, hC_pos, fun Q hQ ↦ ?_⟩
  choose EG hEG_sub hEG_card hEG_bound using fun G : T ↦ hEG_ex G Q hQ
  have hEG_fin : ∀ G : T, (EG G).Finite := fun G ↦
    (finite_dyadicDiscrWindow _ Q).subset (hEG_sub G)
  let Ebar_finset := T.attach.biUnion fun G ↦ (hEG_fin G).toFinset
  let E : Set {F : IntermediateField k Ω // FiniteDimensional k F} :=
    dyadicDiscrWindow (extFamily k Ω p) Q ∩
      mapFiniteIntermediateField ι ⁻¹' (Ebar_finset : Set _)
  have hE_sub : E ⊆ dyadicDiscrWindow (extFamily k Ω p) Q := Set.inter_subset_left
  have hE_fin : E.Finite := (finite_dyadicDiscrWindow _ Q).subset hE_sub
  have hE_ncard : (E.ncard : ℝ) ≤ C * Q ^ ε := by
    have himg : mapFiniteIntermediateField ι '' E ⊆ (Ebar_finset : Set _) :=
      fun _ ⟨_, hK, hEq⟩ ↦ hEq ▸ hK.2
    have h1 : E.ncard ≤ Ebar_finset.card := by
      rw [← Set.ncard_image_of_injective E (mapFiniteIntermediateField_injective ι),
        ← Set.ncard_coe_finset Ebar_finset]
      exact Set.ncard_le_ncard himg Ebar_finset.finite_toSet
    have h2 : Ebar_finset.card ≤ ∑ G ∈ T.attach, (EG G).ncard := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun G _ ↦ ?_)
      rw [Set.ncard_eq_toFinset_card _ (hEG_fin G)]
    calc (E.ncard : ℝ)
        ≤ ∑ G ∈ T.attach, ((EG G).ncard : ℝ) := by exact_mod_cast h1.trans h2
      _ ≤ ∑ G ∈ T.attach, CG G * Q ^ ε := Finset.sum_le_sum fun G _ ↦ hEG_card G
      _ = C * Q ^ ε := (Finset.sum_mul _ _ _).symm
  refine ⟨E, hE_sub, hE_ncard, fun K hK x hx ↦ ?_⟩
  obtain ⟨hKw, hK_not_E⟩ := hK
  obtain ⟨hK_ext, hQ_lt, hQ_le⟩ := mem_dyadicDiscrWindow_iff.mp hKw
  let K' := mapFiniteIntermediateField ι K
  have hK'_not_Ebar : K' ∉ (Ebar_finset : Set _) := fun hmem ↦ hK_not_E ⟨hKw, hmem⟩
  have hK'_ext : K' ∈ extFamily k Ωbar p :=
    (mapFiniteIntermediateField_mem_extFamily_iff ι).mpr hK_ext
  rw [extFamily_eq_biUnion_galoisGroupFamily k Ωbar p] at hK'_ext
  simp only [Set.mem_iUnion, exists_prop] at hK'_ext
  obtain ⟨G₀, hG₀_tr, hK'_G₀⟩ := hK'_ext
  let G : T := ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀_tr⟩⟩
  have hK'_win : K' ∈ dyadicDiscrWindow (galoisGroupFamily k Ωbar p G.val) Q := by
    rw [mem_dyadicDiscrWindow_iff, discr_mapFiniteIntermediateField]
    exact ⟨hK'_G₀, hQ_lt, hQ_le⟩
  have hK'_not_EG : K' ∉ EG G := fun hmem ↦
    hK'_not_Ebar (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨G, Finset.mem_attach _ G, (hEG_fin G).mem_toFinset.mpr hmem⟩))
  have hx' : (Real.log |(NumberField.discr K'.val : ℝ)|) ^
      ((42 * (p.factorial : ℝ) ^ 2) / ε) ≤ x := by
    rwa [discr_mapFiniteIntermediateField]
  have hlog_gt1 : 1 < Real.log |(NumberField.discr K.val : ℝ)| :=
    one_lt_log_abs_discr_of_mem_extFamily hp.two_le hK_ext
  have hexp_pos : 0 < (42 * (p.factorial : ℝ) ^ 2) / ε := by
    have : 0 < p.factorial := Nat.factorial_pos p
    positivity
  have hx_gt1 : 1 < x := lt_of_lt_of_le (Real.one_lt_rpow hlog_gt1 hexp_pos) hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hc_le : c ≤ cG G := Finset.inf'_le cG (Finset.mem_attach _ G)
  calc 2 * c * x / Real.log x
      ≤ 2 * cG G * x / Real.log x := by
        refine div_le_div_of_nonneg_right ?_ hlogx_pos.le
        nlinarith
    _ ≤ TauCeti.primeCount K'.val Set.univ x := hEG_bound G K' ⟨hK'_win, hK'_not_EG⟩ x hx'
    _ = TauCeti.primeCount K.val Set.univ x := primeCount_univ_mapFiniteIntermediateField ι K x

/-! ### Relative degree-one prime-counting lower bounds (`π_{K/k}^{(1)}`) -/

/-- **Relative degree-one prime-counting lower bound on subfamilies `S ⊆ F`**. Let `d ≥ 2` and
let `F` be either `galoisGroupFamily k Ω d G` (`G = ⊤` or `d.Prime ∧ IsPretransitive G (Fin d)`)
or `extFamily k Ω d` (`d.Prime`). Then there exists `c > 0` such that for every `0 < ε ≤ 1 / 2`,
there exists `C > 0` such that for every `S ⊆ F` and `Q ≥ 1`, outside an exceptional set
`E ⊆ F(Q)` of size `|E| ≤ C · Q^ε`, every `K ∈ S(Q) \ E` satisfies `c x / log x ≤ π_{K/k}^{(1)}(x)`
for all `x ≥ (log |d_K|)^{42 (d!)^2 / ε}`. -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_relDegOnePrimeCount
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (d : ℕ) (hd : 2 ≤ d)
    (F : Set {L : IntermediateField k Ω // FiniteDimensional k L})
    (hF : (∃ G : Subgroup (Equiv.Perm (Fin d)),
        (G = ⊤ ∨ (d.Prime ∧ MulAction.IsPretransitive G (Fin d))) ∧
        F = galoisGroupFamily k Ω d G) ∨
      (d.Prime ∧ F = extFamily k Ω d)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}), S ⊆ F →
          ∀ (Q : ℝ), 1 ≤ Q →
            ∃ E ⊆ dyadicDiscrWindow F Q,
              (E.ncard : ℝ) ≤ C * Q ^ ε ∧
              ∀ K ∈ dyadicDiscrWindow S Q \ E,
                ∀ (x : ℝ),
                  (Real.log |(NumberField.discr K.val : ℝ)|) ^
                    ((42 * (d.factorial : ℝ) ^ 2) / ε) ≤ x →
                  c * x / Real.log x ≤ relDegOnePrimeCount k K.val x := by
  have hF_ext : F ⊆ extFamily k Ω d := by
    rcases hF with ⟨G, _, rfl⟩ | ⟨_, rfl⟩
    · exact galoisGroupFamily_subset_extFamily k Ω d G
    · exact Set.Subset.rfl
  have hfull : ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow F Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow F Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * (d.factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x := by
    rcases hF with ⟨G, hG, rfl⟩ | ⟨hp, rfl⟩
    · exact lemkeOliverThornerZaman_primeCount k Ω d hd G hG
    · exact lemkeOliverThornerZaman_primeCount_prime_degree k Ω d hp
  obtain ⟨c, hc_pos, hC₀_ex⟩ := hfull
  obtain ⟨C_HM, hCHM_pos, hCHM_bound⟩ := exists_ncard_dyadicDiscrWindow_le_pow k d
  let D : ℕ := d * Module.finrank ℚ k
  let A : ℝ := (D : ℝ) + 1 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < A := by positivity
  let X₀ : ℝ := max (Real.exp 2) ((4 * A / c) ^ 4)
  let Q₀ : ℝ := max (Real.exp 2) (Real.exp (Real.sqrt X₀))
  have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  refine ⟨c, hc_pos, fun ε hε hε_le ↦ ?_⟩
  obtain ⟨C₀, hC₀_pos, hE₀_ex⟩ := hC₀_ex ε hε hε_le
  let C : ℝ := max C₀ (C_HM * Q₀ ^ (D * (D + 1)))
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun S hSF Q hQ ↦ ?_⟩
  by_cases hQ_lt : Q < Q₀
  · -- Small-`Q` regime (`1 ≤ Q < Q₀`): absorb the entire finite window `F(Q)` into `E`.
    refine ⟨dyadicDiscrWindow F Q, Set.Subset.rfl, ?_, fun K hK _ _ ↦
      False.elim (hK.2 (dyadicDiscrWindow_mono hSF Q hK.1))⟩
    have hcard := hCHM_bound F Q hF_ext hQ
    have hpow_mono : Q ^ (D * (D + 1)) ≤ Q₀ ^ (D * (D + 1)) :=
      pow_le_pow_left₀ (by linarith) hQ_lt.le _
    have h1_rpow : 1 ≤ Q ^ ε := Real.one_le_rpow hQ hε.le
    calc ((dyadicDiscrWindow F Q).ncard : ℝ)
        ≤ C_HM * Q ^ (D * (D + 1)) := hcard
      _ ≤ C_HM * Q₀ ^ (D * (D + 1)) := mul_le_mul_of_nonneg_left hpow_mono hCHM_pos.le
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * Q ^ ε := mul_le_mul_of_nonneg_left h1_rpow hC_pos.le
  · -- Large-`Q` regime (`Q ≥ Q₀`): `π_K(x) - π_{K/k}^{(1)}(x) ≤ A √x ≤ c x / log x`.
    have hQ_ge : Q₀ ≤ Q := le_of_not_gt hQ_lt
    obtain ⟨E₀, hE₀_sub, hE₀_card, hE₀_bound⟩ := hE₀_ex Q hQ
    refine ⟨E₀, hE₀_sub, ?_, fun K hK x hx ↦ ?_⟩
    · exact hE₀_card.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))
    · have hKF : K ∈ dyadicDiscrWindow F Q \ E₀ := ⟨dyadicDiscrWindow_mono hSF Q hK.1, hK.2⟩
      have h2c := hE₀_bound K hKF x hx
      obtain ⟨hKS, hQ_lt_d, _⟩ := mem_dyadicDiscrWindow_iff.mp hK.1
      have hK_ext : K ∈ extFamily k Ω d := hF_ext (hSF hKS)
      set L := Real.log |(NumberField.discr K.val : ℝ)|
      set M := (42 * (d.factorial : ℝ) ^ 2) / ε
      have hL_gt_logQ₀ : Real.log Q₀ < L :=
        Real.log_lt_log hQ₀_pos (lt_of_le_of_lt hQ_ge hQ_lt_d)
      have h2_le_logQ₀ : 2 ≤ Real.log Q₀ :=
        (Real.le_log_iff_exp_le hQ₀_pos).mpr (le_max_left _ _)
      have hsqrtX₀_le_logQ₀ : Real.sqrt X₀ ≤ Real.log Q₀ :=
        (Real.le_log_iff_exp_le hQ₀_pos).mpr (le_max_right _ _)
      have hL_gt2 : 2 < L := lt_of_le_of_lt h2_le_logQ₀ hL_gt_logQ₀
      have hsqrtX₀_lt_L : Real.sqrt X₀ < L := lt_of_le_of_lt hsqrtX₀_le_logQ₀ hL_gt_logQ₀
      have hfac_ge1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
      have hM_ge2 : 2 ≤ M := (le_div_iff₀ hε).mpr (by nlinarith)
      have hL2_le_x : L ^ 2 ≤ x := by
        calc L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_two L).symm
          _ ≤ L ^ M := Real.rpow_le_rpow_of_exponent_le (by linarith) hM_ge2
          _ ≤ x := hx
      have hX₀_pos : 0 < X₀ := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
      have hX₀_le_L2 : X₀ ≤ L ^ 2 := by
        rw [← Real.sq_sqrt hX₀_pos.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtX₀_lt_L.le 2
      have hX₀_le_x : X₀ ≤ x := hX₀_le_L2.trans hL2_le_x
      have hx_gt1 : 1 < x := by
        have he2 : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr two_pos
        exact lt_of_lt_of_le he2 ((le_max_left _ _).trans hX₀_le_x)
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hL_le_sqrtx : L ≤ Real.sqrt x := (Real.le_sqrt (by linarith) hx_pos.le).mpr hL2_le_x
      set u := x ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
      have hu2 : u ^ 2 = Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hu4 : u ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      have h4Ac_le_u : 4 * A / c ≤ u := by
        have hpow4 : (4 * A / c) ^ 4 ≤ u ^ 4 := by
          rw [hu4]; exact (le_max_right _ _).trans hX₀_le_x
        exact le_of_pow_le_pow_left₀ (by norm_num) hu_pos.le hpow4
      have hlogx_le : Real.log x ≤ 4 * u := by
        have hlog_eq : Real.log x = 4 * Real.log u := by
          rw [← hu4, Real.log_pow]; norm_num
        have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        linarith
      have hAlog_le : A * Real.log x ≤ c * Real.sqrt x := by
        have hcu : 4 * A ≤ u * c := (div_le_iff₀ hc_pos).mp h4Ac_le_u
        calc A * Real.log x ≤ A * (4 * u) := mul_le_mul_of_nonneg_left hlogx_le hA_pos.le
          _ = (4 * A) * u := by ring
          _ ≤ (u * c) * u := mul_le_mul_of_nonneg_right hcu hu_pos.le
          _ = c * u ^ 2 := by ring
          _ = c * Real.sqrt x := by rw [hu2]
      have hAsqrt_le : A * Real.sqrt x ≤ c * x / Real.log x := by
        refine (le_div_iff₀ hlogx_pos).mpr ?_
        calc A * Real.sqrt x * Real.log x
            = (A * Real.log x) * Real.sqrt x := by ring
          _ ≤ (c * Real.sqrt x) * Real.sqrt x :=
              mul_le_mul_of_nonneg_right hAlog_le (Real.sqrt_nonneg x)
          _ = c * (Real.sqrt x * Real.sqrt x) := by ring
          _ = c * x := by rw [Real.mul_self_sqrt hx_pos.le]
      have _ : IsScalarTower ℚ k K.val := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
      have hdegQ : Module.finrank ℚ K.val = D := by
        rw [← Module.finrank_mul_finrank ℚ k K.val, mem_extFamily_iff.mp hK_ext, mul_comm]
      have hdiff := primeCount_univ_sub_relDegOnePrimeCount_le k K.val x
      rw [hdegQ] at hdiff
      change TauCeti.primeCount K.val Set.univ x - relDegOnePrimeCount k K.val x ≤
        (D : ℝ) * Real.sqrt x + L / Real.log 2 at hdiff
      have herr_le : (D : ℝ) * Real.sqrt x + L / Real.log 2 ≤ A * Real.sqrt x := by
        have hdiv_le : L / Real.log 2 ≤ Real.sqrt x / Real.log 2 :=
          div_le_div_of_nonneg_right hL_le_sqrtx hlog2_pos.le
        have hArw : A * Real.sqrt x = (D : ℝ) * Real.sqrt x + Real.sqrt x / Real.log 2 := by
          dsimp [A]; ring
        linarith
      have h2crw : 2 * c * x / Real.log x = 2 * (c * x / Real.log x) := by ring
      linarith

/-- **Symmetric-group specialization of `lemkeOliverThornerZaman_relDegOnePrimeCount`.** -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_relDegOnePrimeCount_symmetric
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}),
          S ⊆ galoisGroupFamily k Ω n ⊤ →
          ∀ (Q : ℝ), 1 ≤ Q →
            ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily k Ω n ⊤) Q,
              (E.ncard : ℝ) ≤ C * Q ^ ε ∧
              ∀ K ∈ dyadicDiscrWindow S Q \ E,
                ∀ (x : ℝ),
                  (Real.log |(NumberField.discr K.val : ℝ)|) ^
                    ((42 * (n.factorial : ℝ) ^ 2) / ε) ≤ x →
                  c * x / Real.log x ≤ relDegOnePrimeCount k K.val x :=
  lemkeOliverThornerZaman_relDegOnePrimeCount k Ω n hn (galoisGroupFamily k Ω n ⊤)
    (Or.inl ⟨⊤, Or.inl rfl, rfl⟩)

/-- **Prime-degree specialization of `lemkeOliverThornerZaman_relDegOnePrimeCount`.** -/
@[megatheorem_corollary]
theorem lemkeOliverThornerZaman_relDegOnePrimeCount_prime_degree
    (k : Type u) (Ω : Type v) [Field k] [NumberField k] [Field Ω] [Algebra k Ω]
    (p : ℕ) (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (S : Set {L : IntermediateField k Ω // FiniteDimensional k L}),
          S ⊆ extFamily k Ω p →
          ∀ (Q : ℝ), 1 ≤ Q →
            ∃ E ⊆ dyadicDiscrWindow (extFamily k Ω p) Q,
              (E.ncard : ℝ) ≤ C * Q ^ ε ∧
              ∀ K ∈ dyadicDiscrWindow S Q \ E,
                ∀ (x : ℝ),
                  (Real.log |(NumberField.discr K.val : ℝ)|) ^
                    ((42 * (p.factorial : ℝ) ^ 2) / ε) ≤ x →
                  c * x / Real.log x ≤ relDegOnePrimeCount k K.val x :=
  lemkeOliverThornerZaman_relDegOnePrimeCount k Ω p hp.two_le (extFamily k Ω p)
    (Or.inr ⟨hp, rfl⟩)

end ApproximateArtin

/-! ### Unconditional base-case (`d = 1`) and `2 ≤ d` threshold-sharpness witnesses -/

/-- Scoped `NumberField` instance on the bottom intermediate field `⊥ : IntermediateField k Ω`. -/
scoped instance instNumberFieldBotIntermediateField (k Ω : Type*) [Field k] [NumberField k]
    [Field Ω] [Algebra k Ω] : NumberField (⊥ : IntermediateField k Ω) :=
  NumberField.of_module_finite k (⊥ : IntermediateField k Ω)

private theorem discr_bot_intermediateField (k Ω : Type*) [Field k] [NumberField k] [Field Ω]
    [Algebra k Ω] :
    NumberField.discr (⊥ : IntermediateField k Ω) = NumberField.discr k :=
  NumberField.discr_eq_discr_of_ringEquiv _ (IntermediateField.botEquiv k Ω).toRingEquiv

/-- When `|d_k| ≤ Q`, the degree-`1` dyadic window `(extFamily k Ω 1)(Q)` is empty. -/
theorem dyadicDiscrWindow_extFamily_one_eq_empty_of_abs_discr_le (k Ω : Type*) [Field k]
    [NumberField k] [Field Ω] [Algebra k Ω] {Q : ℝ}
    (hQ : |(NumberField.discr k : ℝ)| ≤ Q) :
    dyadicDiscrWindow (extFamily k Ω 1) Q = ∅ := by
  ext K
  simp only [mem_dyadicDiscrWindow_iff, extFamily_one_eq_singleton, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl hgt _
  rw [discr_bot_intermediateField] at hgt
  linarith

/-- Over `ℚ`, `|d_ℚ| = 1`, so `(extFamily ℚ Ω 1)(Q)` and `(galoisGroupFamily ℚ Ω 1 ⊤)(Q)` are
empty for every `Q ≥ 1`. -/
theorem dyadicDiscrWindow_extFamily_rat_one_eq_empty (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    {Q : ℝ} (hQ : 1 ≤ Q) :
    dyadicDiscrWindow (extFamily ℚ Ω 1) Q = ∅ ∧
      dyadicDiscrWindow (galoisGroupFamily ℚ Ω 1 ⊤) Q = ∅ := by
  have heq := dyadicDiscrWindow_extFamily_one_eq_empty_of_abs_discr_le ℚ Ω (Q := Q)
    (by rw [NumberField.discr_rat]; norm_num; exact hQ)
  exact ⟨heq, galoisGroupFamily_one_top_eq_extFamily ℚ Ω ▸ heq⟩

/-- **Unconditional `d = 1` base case over `ℚ` under standard Lean axioms.** Because
`(galoisGroupFamily ℚ Ω 1 ⊤)(Q)` is empty for `Q ≥ 1`, the Lemke Oliver-Thorner-Zaman bound
holds unconditionally under standard Lean axioms at `d = 1` over `ℚ` with `E = ∅`. -/
theorem primeCount_dyadicDiscrWindow_rat_one (Ω : Type*) [Field Ω] [Algebra ℚ Ω] :
    ∃ c : ℝ, 0 < c ∧ ∀ (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ), 1 ≤ Q →
        ∃ E ⊆ dyadicDiscrWindow (galoisGroupFamily ℚ Ω 1 ⊤) Q,
          (E.ncard : ℝ) ≤ C * Q ^ ε ∧
          ∀ K ∈ dyadicDiscrWindow (galoisGroupFamily ℚ Ω 1 ⊤) Q \ E,
            ∀ (x : ℝ),
              (Real.log |(NumberField.discr K.val : ℝ)|) ^
                ((42 * ((1 : ℕ).factorial : ℝ) ^ 2) / ε) ≤ x →
              2 * c * x / Real.log x ≤ TauCeti.primeCount K.val Set.univ x := by
  refine ⟨1, one_pos, fun ε hε ↦ ⟨1, one_pos, fun Q hQ ↦ ?_⟩⟩
  rw [(dyadicDiscrWindow_extFamily_rat_one_eq_empty Ω hQ).2]
  refine ⟨∅, Set.Subset.rfl, ?_, fun _ hK _ _ ↦ False.elim hK.1⟩
  simp only [Set.ncard_empty, Nat.cast_zero, one_mul]
  exact Real.rpow_nonneg (by linarith) ε

/-- **Sharpness of the `2 ≤ d` hypothesis.** At `d = 1`, the field `K = ⟨⊥, inferInstance⟩ ∈
extFamily ℚ Ω 1` lies in `dyadicDiscrWindow (extFamily ℚ Ω 1) (3 / 4)` (`3 / 4 < |d_ℚ| = 1 ≤ 3 / 2`)
and has `log |d_K| = log 1 = 0`, so at `x = 3 / 2 ≥ 0^{42 / ε}` one has `π_K(3 / 2) = 0`,
refuting `2 c x / log x ≤ π_K(x)` for every `c > 0`. By contrast, `2 ≤ d` forces `|d_K| ≥ 3` and
`log |d_K| > 1` (`one_lt_log_abs_discr_of_mem_extFamily`). -/
theorem not_primeCount_lower_bound_bot_rat (Ω : Type*) [Field Ω] [Algebra ℚ Ω]
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let K : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} := ⟨⊥, inferInstance⟩
    K ∈ dyadicDiscrWindow (extFamily ℚ Ω 1) (3 / 4) ∧
      (Real.log |(NumberField.discr K.val : ℝ)|) ^ ((42 * ((1 : ℕ).factorial : ℝ) ^ 2) / ε) ≤
        (3 / 2 : ℝ) ∧
      ¬ (2 * c * (3 / 2 : ℝ) / Real.log (3 / 2) ≤ TauCeti.primeCount K.val Set.univ (3 / 2)) := by
  intro K
  have hdiscr : NumberField.discr K.val = 1 :=
    (discr_bot_intermediateField ℚ Ω).trans NumberField.discr_rat
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_dyadicDiscrWindow_iff, extFamily_one_eq_singleton, Set.mem_singleton_iff, hdiscr]
    exact ⟨rfl, by norm_num, by norm_num⟩
  · rw [hdiscr, Int.cast_one, abs_one, Real.log_one, Real.zero_rpow (by positivity)]
    norm_num
  · have hzero : TauCeti.primeCount K.val Set.univ (3 / 2) = 0 :=
      TauCeti.primeCount_eq_zero_of_lt_two (K := K.val) Set.univ (by norm_num : (3 / 2 : ℝ) < 2)
    rw [hzero, not_le]
    have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    positivity

end NumberField

end
