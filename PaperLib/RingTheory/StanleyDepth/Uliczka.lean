module

public import PaperLib.RingTheory.StanleyDepth.HilbertSeries
public import PaperLib.RingTheory.StanleyDepth.RationalPositivity

import PaperLib.Algebra.DirectSum.Homogeneous
import PaperLib.RingTheory.StanleyDepth.MaximalIdeal
import PaperLib.RingTheory.StanleyDepth.PrimeFiltration

/-!
# Hilbert–Serre Numerator and Uliczka's Positivity Theorem

Coarsening bridges for homogeneous submodules and Stanley depth, the Hilbert–Serre numerator
polynomial `hilbertSerreNumerator` and its positive evaluation at $1$, Uliczka's rational
positivity theorem characterizing $\mathbb{Z}$-graded Hilbert depth via nonnegative Laurent or
formal power-series coefficients of $(1 - X)^e \mathrm{HP}_M(X)$, the Krull-dimension upper bound
$\mathrm{hdepth}_1(M) \le \dim M$, and the exact evaluation
$\mathrm{sdepth}(\mathfrak{m}) = \mathrm{sdepth}_1(\mathfrak{m}) = \mathrm{hdepth}_n(\mathfrak{m})
= \mathrm{hdepth}_1(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$ on the homogeneous maximal ideal.

## Main declarations

- `MvPolynomial.coarsenMultigradedPiece_submoduleMultigradedPiece`,
  `MvPolynomial.stanleyDepth_le_zStanleyDepth_coarsen`: coarsening compatibility on
  $\mathbb{Z}^\sigma$-homogeneous submodules and comparison $\mathrm{sdepth}(M) \le
  \mathrm{sdepth}_1(M)$.
- `MvPolynomial.hilbertSerreNumerator`, `MvPolynomial.eq_hilbertSerreNumerator_of_mul_eq`,
  `MvPolynomial.hilbertSerreNumerator_of_subsingleton`, `MvPolynomial.hilbertSerreNumerator_spec`,
  `MvPolynomial.zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow`,
  `MvPolynomial.eval_one_hilbertSerreNumerator_pos`,
  `MvPolynomial.exists_unique_hilbertSerreNumerator`: Hilbert–Serre numerator and $G(1) > 0$.
- `MvPolynomial.zHilbertDepth_eq_sSup_laurentSeries`,
  `MvPolynomial.zHilbertDepth_eq_sSup_powerSeries`,
  `MvPolynomial.exists_max_zHilbertDepth_of_nontrivial`,
  `MvPolynomial.zHilbertDepth_le_zModuleDim`: Uliczka's positivity theorem and $\mathrm{hdepth}_1
  \le \dim M$.
- `MvPolynomial.zHilbertDepth_coordVarIdeal_univ_eq`,
  `MvPolynomial.multigradedHilbertDepth_coordVarIdeal_univ_eq`,
  `MvPolynomial.zStanleyDepth_coordVarIdeal_univ_eq`,
  `MvPolynomial.hilbertSerreNumerator_zGradedPiece`,
  `MvPolynomial.hilbertSerreNumerator_coordVarIdeal_univ`,
  `MvPolynomial.zHilbertDepth_coordVarIdeal_univ_fin_three_rat`: maximal-ideal and $\mathbb{Q}$
  witnesses.

## References

* Adrian Popescu, *An algorithm to compute the Hilbert depth*, arXiv:1307.6084 (2013) (source
  licensed under CC-PDDC).
-/

@[expose] public section

open DirectSum
open scoped LaurentSeries

namespace MvPolynomial

/-! ### 1. Coarsening bridge for homogeneous submodules and Stanley depth comparison -/

section CoarseningSubmodule

/-- Coarsening commutes with `submoduleMultigradedPiece` on every $\mathbb{Z}^\sigma$-homogeneous
submodule `U` of `(M, ℳ)`. -/
theorem coarsenMultigradedPiece_submoduleMultigradedPiece {K σ M : Type*} [CommRing K]
    [DecidableEq (σ →₀ ℤ)] [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] {ℳ : (σ →₀ ℤ) → Submodule K M}
    [DirectSum.Decomposition ℳ] {U : Submodule (MvPolynomial σ K) M} (hU : U.IsHomogeneous ℳ) :
    TauCeti.coarsenGrading (submoduleMultigradedPiece ℳ U) totalIntDegree =
      submoduleZGradedPiece (TauCeti.coarsenGrading ℳ totalIntDegree) U := by
  classical
  funext d
  refine le_antisymm
    (TauCeti.coarsenGrading_le_iff.mpr fun a ha u hu ↦
      ha ▸ TauCeti.mem_coarsenGrading_of_mem totalIntDegree hu)
    fun u hu ↦ ?_
  have hproj_zero : ∀ a : σ →₀ ℤ, totalIntDegree a ≠ d →
      (DirectSum.decompose ℳ (u : M) a : M) = 0 := fun a had ↦ by
    rw [mem_submoduleZGradedPiece_iff, TauCeti.mem_coarsenGrading_iff] at hu
    exact hu a had
  have hu_sum : u = ∑ a ∈ (DirectSum.decompose ℳ (u : M)).support,
      (⟨(DirectSum.decompose ℳ (u : M) a : M), hU a u.property⟩ : U) := by
    ext; rw [Submodule.coe_sum]; exact (DirectSum.sum_support_decompose ℳ (u : M)).symm
  rw [hu_sum]; refine Submodule.sum_mem _ fun a _ ↦ ?_
  by_cases had : totalIntDegree a = d
  · exact had ▸ TauCeti.mem_coarsenGrading_of_mem (ℳ := submoduleMultigradedPiece ℳ U)
      totalIntDegree (DirectSum.decompose ℳ (u : M) a).property
  · have h0 : (⟨(DirectSum.decompose ℳ (u : M) a : M), hU a u.property⟩ : U) = 0 :=
      Subtype.ext (hproj_zero a had)
    rw [h0]; exact Submodule.zero_mem _

private lemma zCoordRetract_stanleyEval_bridge {K σ M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] (m : M) (Z : Finset σ) :
    let ρ := coordGradedAlgRetract K (zGradedPiece K σ) monomial_coeff_mem_zGradedPiece Z
    (Function.Injective (retractStanleyEval ρ m) ↔ Function.Injective (stanleyEval K m Z)) ∧
      retractStanleySubspace ρ m = stanleySubspace K m Z := by
  classical
  intro ρ
  let ι : MvPolynomial ↥Z K →ₐ[K] MvPolynomial σ K := rename Subtype.val
  let π : MvPolynomial σ K →ₐ[K] MvPolynomial ↥Z K :=
    aeval fun i : σ ↦ if hi : i ∈ Z then X ⟨i, hi⟩ else 0
  have hπι : π.comp ι = AlgHom.id K _ := algHom_ext fun ⟨i, hi⟩ ↦ by simp [ι, π, hi]
  have hιπ : ι.comp π = ρ.endomorphism := algHom_ext fun i ↦ by
    by_cases hi : i ∈ Z
    · simp [ι, π, ρ, hi, coordGradedAlgRetract_X_of_mem _ hi]
    · simp [ι, π, ρ, hi, coordGradedAlgRetract_X_of_notMem _ hi]
  let eZ : MvPolynomial ↥Z K ≃ₗ[K] ρ.RetractModule :=
    { toFun := fun f ↦ ⟨⟨ι f, GradedAlgRetract.mem_subalgebra_iff.mpr <| by
        rw [← hιπ, AlgHom.comp_apply, show π (ι f) = f from AlgHom.congr_fun hπι f]⟩⟩
      invFun := fun y ↦ π (y.val : MvPolynomial σ K)
      left_inv := fun f ↦ AlgHom.congr_fun hπι f
      right_inv := fun y ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext <| by
        change (ι.comp π) (y.val : MvPolynomial σ K) = y.val
        rw [hιπ]; exact ρ.endomorphism_coe_subalgebra y.val
      map_add' := fun f g ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext (map_add ι f g)
      map_smul' := fun c f ↦ GradedAlgRetract.RetractModule.ext <| Subtype.ext (map_smul ι c f) }
  have hcomp : retractStanleyEval ρ m ∘ₗ eZ.toLinearMap = stanleyEval K m Z :=
    LinearMap.ext fun f ↦ by
      change ((ι f : MvPolynomial σ K) • m) = stanleyEval K m Z f; simp [ι, stanleyEval_apply]
  refine ⟨⟨fun hinj ↦ hcomp ▸ hinj.comp eZ.injective, fun hinj ↦ ?_⟩, ?_⟩
  · exact Function.Injective.of_comp_right
      (hcomp.symm ▸ hinj : Function.Injective ((retractStanleyEval ρ m).comp eZ.toLinearMap))
      eZ.surjective
  · change LinearMap.range (retractStanleyEval ρ m) = _
    rw [stanleySubspace_def, ← hcomp, LinearMap.range_comp_of_range_eq_top _ eZ.range]

/-- Coarsening inequality $\mathrm{sdepth}(M) \le \mathrm{sdepth}_1(M)$ over a field `K`,
embedding every coordinate Stanley decomposition `(m, Z)` of `(M, ℳ)` as a $\mathbb{Z}$-graded
Stanley decomposition of `(M, TauCeti.coarsenGrading ℳ totalIntDegree)`. -/
theorem stanleyDepth_le_zStanleyDepth_coarsen {K σ M : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] (ℳ : (σ →₀ ℤ) → Submodule K M) :
    stanleyDepth ℳ ≤ zStanleyDepth σ (TauCeti.coarsenGrading ℳ totalIntDegree) := by
  refine sSup_le ?_; rintro _ ⟨r, m, Z, hSD, rfl⟩
  let ρ : Fin r → GradedAlgRetract (zGradedPiece K σ) := fun i ↦
    coordGradedAlgRetract K (zGradedPiece K σ) monomial_coeff_mem_zGradedPiece (Z i)
  have hZD : IsZStanleyDecomposition (TauCeti.coarsenGrading ℳ totalIntDegree) ρ m := by
    refine ⟨fun i ↦ ⟨?_, (zCoordRetract_stanleyEval_bridge (m i) (Z i)).1.mpr (hSD.1 i).2⟩, ?_⟩
    · obtain ⟨a, ha⟩ := (hSD.1 i).1
      exact ⟨totalIntDegree a, TauCeti.mem_coarsenGrading_of_mem totalIntDegree ha⟩
    · convert hSD.2 using 1; funext i; exact (zCoordRetract_stanleyEval_bridge (m i) (Z i)).2
  have hdepth : decompStanleyDepth Z = decompHilbertDepth ρ := by
    rw [decompHilbertDepth_eq_iInf, decompStanleyDepth_def]
    exact (iInf_congr fun i ↦
      mvPolyGradedDepth_coordGradedAlgRetract monomial_coeff_mem_zGradedPiece (Z i)).symm
  exact hdepth ▸ le_sSup ⟨r, ρ, m, hZD, rfl⟩

end CoarseningSubmodule

/-! ### 2. Hilbert–Serre numerator and positive multiplicity -/

section HilbertSerreDef

/-- Hilbert–Serre numerator polynomial $G(X) \in \mathbb{Z}[X]$ satisfying
$(1 - X)^{\dim M} \mathrm{HP}_M(X) = G(X)$ in `PowerSeries ℤ` when such a polynomial exists,
and `0` otherwise. -/
noncomputable def hilbertSerreNumerator (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    (ℳ : ℤ → Submodule K M) : Polynomial ℤ := by
  classical
  exact if h : ∃ G : Polynomial ℤ,
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ =
        (G : PowerSeries ℤ)
    then h.choose else 0

/-- Definitional unfolding of `MvPolynomial.hilbertSerreNumerator`. -/
lemma hilbertSerreNumerator_def (K σ : Type*) [CommRing K] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M] (ℳ : ℤ → Submodule K M) :
    hilbertSerreNumerator K σ ℳ =
      @dite (Polynomial ℤ)
        (∃ G : Polynomial ℤ,
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ =
            (G : PowerSeries ℤ))
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

private lemma coe_polynomial_int_injective {G₁ G₂ : Polynomial ℤ}
    (h : (G₁ : PowerSeries ℤ) = (G₂ : PowerSeries ℤ)) : G₁ = G₂ := by
  ext n; simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff n) h

/-- Uniqueness characterization: if `((1 - X) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ = G`
in `PowerSeries ℤ` for `G : Polynomial ℤ`, then `hilbertSerreNumerator K σ ℳ = G`. -/
theorem eq_hilbertSerreNumerator_of_mul_eq {K σ M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    {ℳ : ℤ → Submodule K M} {G : Polynomial ℤ}
    (h : ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ =
      (G : PowerSeries ℤ)) :
    hilbertSerreNumerator K σ ℳ = G := by
  rw [hilbertSerreNumerator_def]; split_ifs with hex
  · exact coe_polynomial_int_injective (hex.choose_spec.symm.trans h)
  · exact absurd ⟨G, h⟩ hex

@[simp, grind =]
theorem hilbertSerreNumerator_of_subsingleton (K σ : Type*) [CommRing K] [Nontrivial K]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M] [Subsingleton M]
    (ℳ : ℤ → Submodule K M) : hilbertSerreNumerator K σ ℳ = 0 :=
  eq_hilbertSerreNumerator_of_mul_eq (by simp)

end HilbertSerreDef

section HilbertSerreField

variable {K : Type*} (σ : Type*) [Field K] [Finite σ]

private lemma zModuleDim_quotient_eq_ringKrullDim {p : Ideal (MvPolynomial σ K)} [p.IsPrime] :
    (zModuleDim K σ (MvPolynomial σ K ⧸ p) : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial σ K ⧸ p) := by
  have : Nontrivial (MvPolynomial σ K ⧸ p) :=
    Ideal.Quotient.nontrivial_iff.mpr Ideal.IsPrime.ne_top'
  exact (zModuleDim_spec K σ (MvPolynomial σ K ⧸ p)).trans
    (Module.supportDim_quotient_eq_ringKrullDim p)

private lemma exists_hilbertSerre_of_prime_bound {M : Type*} [AddCommGroup M] [Module K M]
    [Module (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] [Nontrivial M] {ℳ : ℤ → Submodule K M}
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ]
    (hneg : ∀ d < 0, ℳ d = ⊥)
    (hprime : ∀ (q : Ideal (MvPolynomial σ K)), q.IsPrime →
      q.IsHomogeneous (zGradedPiece K σ) →
      zModuleDim K σ (MvPolynomial σ K ⧸ q) ≤ zModuleDim K σ M →
      ∃ Gq : Polynomial ℤ, 0 < Gq.eval 1 ∧
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ (MvPolynomial σ K ⧸ q)) *
          zHilbertPowerSeries K (quotientZGradedPiece (zGradedPiece K σ) q) =
          (Gq : PowerSeries ℤ)) :
    ∃ G : Polynomial ℤ, 0 < G.eval 1 ∧
      ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ =
        (G : PowerSeries ℤ) := by
  let S := MvPolynomial σ K; let 𝒜 := zGradedPiece K σ
  let _ : ∀ c : ℤ, Module.Finite K (ℳ c) := moduleFinite_zGradedPiece σ ℳ
  obtain ⟨t, F, p, a, hF_le, g, hF0, hFtop, hF_hom, hp, ha_nn, hg, hsupp⟩ :=
    exists_zHomogeneous_prime_filtration σ ℳ
  have ha0 : ∀ j : Fin t, 0 ≤ a j := ha_nn hneg
  have ht_pos : 0 < t := by
    by_contra! ht0; obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht0
    exact bot_ne_top (hF0.symm.trans hFtop)
  let b : Fin t → ℕ := fun j ↦ (a j).toNat
  have hb_cast : ∀ j : Fin t, ((b j : ℕ) : ℤ) = a j := fun j ↦ Int.toNat_of_nonneg (ha0 j)
  have hstep_series : ∀ (k : ℕ) (hk : k ≤ t),
      zHilbertPowerSeries K (submoduleZGradedPiece ℳ (F ⟨k, Nat.lt_succ_of_le hk⟩)) =
        ∑ j : Fin t, if j.val < k then
          PowerSeries.X ^ b j * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j))
        else 0 := by
    intro k; induction k with
    | zero =>
      intro _; have : Subsingleton ↥(F 0) := by rw [hF0]; infer_instance
      change zHilbertPowerSeries K (submoduleZGradedPiece ℳ (F 0)) = _; simp
    | succ k ih =>
      intro hk; let j₀ : Fin t := ⟨k, hk⟩; have hk' : k ≤ t := Nat.le_of_succ_le hk
      let _ := submoduleZDecomposition (hF_hom j₀.castSucc)
      let _ := submoduleZDecomposition (hF_hom j₀.succ)
      let _ := quotientZDecomposition (hp j₀).2
      let _ := shiftZDecomposition (quotientZGradedPiece 𝒜 (p j₀)) (a j₀)
      have hex := zHilbertPowerSeries_eq_add_of_exact
        (𝒰 := submoduleZGradedPiece ℳ (F j₀.castSucc))
        (ℳ := submoduleZGradedPiece ℳ (F j₀.succ))
        (𝒩 := shiftZGradedPiece (quotientZGradedPiece 𝒜 (p j₀)) (a j₀))
        (f := (Submodule.inclusion (hF_le j₀)).restrictScalars K)
        (g := (g j₀).restrictScalars K) (hg j₀).1 (hg j₀).2.1 (hg j₀).2.2.1
        (fun _ _ hu ↦ hu) (fun c x hx ↦ (hg j₀).2.2.2.1 c x hx)
      have hq_neg : ∀ c < 0, quotientZGradedPiece 𝒜 (p j₀) c = ⊥ := fun c hc ↦ by
        dsimp only [𝒜]; rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hc, Submodule.map_bot]
      have hshift_eq :
          zHilbertPowerSeries K (shiftZGradedPiece (quotientZGradedPiece 𝒜 (p j₀)) (a j₀)) =
            PowerSeries.X ^ b j₀ * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j₀)) := by
        rw [← hb_cast j₀, zHilbertPowerSeries_shiftZGradedPiece_natCast hq_neg]
      have hsingle :
          PowerSeries.X ^ b j₀ * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j₀)) =
            ∑ j : Fin t, if j = j₀ then
              PowerSeries.X ^ b j * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j))
            else 0 := by simp
      change zHilbertPowerSeries K (submoduleZGradedPiece ℳ (F j₀.succ)) = _
      rw [hex, hshift_eq, hsingle]
      change zHilbertPowerSeries K (submoduleZGradedPiece ℳ (F ⟨k, Nat.lt_succ_of_le hk'⟩)) + _ = _
      rw [ih hk', ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.val < k
      · have hj_ne : j ≠ j₀ := fun heq ↦ Nat.ne_of_lt hjk (congrArg Fin.val heq)
        simp [hjk, hj_ne, Nat.lt_succ_of_lt hjk]
      · by_cases hjeq : j = j₀
        · subst hjeq; simp [j₀]
        · have hnot_succ : ¬ j.val < k + 1 := fun hlt ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim hjk (fun h2 ↦ hjeq (Fin.ext h2))
          simp [hjk, hjeq, hnot_succ]
  let eTop : ↥(F (Fin.last t)) ≃ₗ[S] M :=
    (LinearEquiv.ofEq _ _ hFtop).trans Submodule.topEquiv
  have hM_series : zHilbertPowerSeries K ℳ =
      ∑ j : Fin t, PowerSeries.X ^ b j * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j)) := by
    rw [← zHilbertPowerSeries_congr_linearEquiv
      (ℳ := submoduleZGradedPiece ℳ (F (Fin.last t))) (𝒩 := ℳ)
      (eTop.restrictScalars K) (fun _ _ ↦ Iff.rfl)]
    change zHilbertPowerSeries K (submoduleZGradedPiece ℳ (F ⟨t, Nat.lt_succ_of_le le_rfl⟩)) = _
    simpa only [Fin.is_lt, ↓reduceIte] using hstep_series t le_rfl
  let d : ℕ := zModuleDim K σ M; let dj : Fin t → ℕ := fun j ↦ zModuleDim K σ (S ⧸ p j)
  have hd_sup : (d : WithBot ℕ∞) = ⨆ j : Fin t, (dj j : WithBot ℕ∞) := by
    rw [show (d : WithBot ℕ∞) = Module.supportDim S M from zModuleDim_spec K σ M, hsupp]
    exact iSup_congr fun j ↦ by
      let _ : (p j).IsPrime := (hp j).1; exact (zModuleDim_quotient_eq_ringKrullDim σ).symm
  have hdj_le : ∀ j : Fin t, dj j ≤ d := fun j ↦
    Nat.cast_le (α := WithBot ℕ∞).mp (hd_sup ▸ le_iSup (fun i : Fin t ↦ (dj i : WithBot ℕ∞)) j)
  have : Nonempty (Fin t) := ⟨⟨0, ht_pos⟩⟩
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ dj Finset.univ_nonempty
  have hdj₀ : dj j₀ = d := le_antisymm (hdj_le j₀) <| Nat.cast_le (α := WithBot ℕ∞).mp <|
    hd_sup ▸ iSup_le fun j ↦ Nat.cast_le.mpr (hj₀_max j (Finset.mem_univ j))
  choose Gq hGq_pos hGq_eq using fun j : Fin t ↦ hprime (p j) (hp j).1 (hp j).2 (hdj_le j)
  let G : Polynomial ℤ :=
    ∑ j : Fin t, Polynomial.X ^ b j * (1 - Polynomial.X) ^ (d - dj j) * Gq j
  refine ⟨G, ?_, ?_⟩
  · rw [← Polynomial.coe_evalRingHom, map_sum]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin t)),
        0 ≤ (Polynomial.evalRingHom 1)
          (Polynomial.X ^ b j * (1 - Polynomial.X) ^ (d - dj j) * Gq j) := fun j _ ↦ by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, one_pow, one_mul, sub_self]
      have h0pow : 0 ≤ (0 : ℤ) ^ (d - dj j) := by cases d - dj j <;> simp
      exact mul_nonneg h0pow (le_of_lt (hGq_pos j))
    have hterm_pos : 0 < (Polynomial.evalRingHom 1)
        (Polynomial.X ^ b j₀ * (1 - Polynomial.X) ^ (d - dj j₀) * Gq j₀) := by
      simp [hdj₀, hGq_pos j₀]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ j₀))
  · have hG_coe : (G : PowerSeries ℤ) = ∑ j : Fin t,
        PowerSeries.X ^ b j * (1 - PowerSeries.X) ^ (d - dj j) * (Gq j : PowerSeries ℤ) := by
      ext n; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← Polynomial.coeff_coe]; simp
    rw [hM_series, Finset.mul_sum, hG_coe]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) *
          (PowerSeries.X ^ b j * zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j)))
        = PowerSeries.X ^ b j * (1 - PowerSeries.X) ^ (d - dj j) *
            (((1 - PowerSeries.X : PowerSeries ℤ) ^ dj j) *
              zHilbertPowerSeries K (quotientZGradedPiece 𝒜 (p j))) := by
            have hd_eq : d = d - dj j + dj j := (Nat.sub_add_cancel (hdj_le j)).symm
            conv_lhs => rw [hd_eq, pow_add]
            ring
      _ = PowerSeries.X ^ b j * (1 - PowerSeries.X) ^ (d - dj j) * (Gq j : PowerSeries ℤ) := by
            rw [hGq_eq j]

private lemma exists_hilbertSerre_quotient_prime :
    ∀ (d : ℕ) (p : Ideal (MvPolynomial σ K)), p.IsPrime →
      p.IsHomogeneous (zGradedPiece K σ) → zModuleDim K σ (MvPolynomial σ K ⧸ p) = d →
      ∃ Gp : Polynomial ℤ, 0 < Gp.eval 1 ∧
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) *
          zHilbertPowerSeries K (quotientZGradedPiece (zGradedPiece K σ) p) =
          (Gp : PowerSeries ℤ) := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro p hp_prime hp_hom hd; let _ : p.IsPrime := hp_prime
    cases d with
    | zero =>
      have hkrull : ringKrullDim (MvPolynomial σ K ⧸ p) ≤ 0 := by
        rw [← zModuleDim_quotient_eq_ringKrullDim σ, hd]; rfl
      obtain rfl := eq_coordVarIdeal_univ_of_isHomogeneous_isPrime_ringKrullDim_le_zero
        hp_hom hkrull
      exact ⟨1, by simp, by simp⟩
    | succ d' =>
      have h1 : 1 ≤ ringKrullDim (MvPolynomial σ K ⧸ p) := by
        rw [← zModuleDim_quotient_eq_ringKrullDim σ, hd]
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_add_left 1 d'))
      obtain ⟨i, hi⟩ := exists_X_notMem_of_isHomogeneous_isPrime_one_le_ringKrullDim hp_hom h1
      let I : Ideal (MvPolynomial σ K) := p ⊔ Ideal.span {(X i : MvPolynomial σ K)}
      have hspan_hom : (Ideal.span {(X i : MvPolynomial σ K)}).IsHomogeneous (zGradedPiece K σ) :=
        Ideal.homogeneous_span (zGradedPiece K σ) _
          (by rintro _ rfl; exact ⟨1, X_mem_zGradedPiece i⟩)
      have hI_hom : I.IsHomogeneous (zGradedPiece K σ) :=
        Submodule.IsHomogeneous.sup hp_hom hspan_hom
      have hXi_mem : (X i : MvPolynomial σ K) ∈ coordVarIdeal K (Set.univ : Set σ) := by
        rw [mem_coordVarIdeal_univ_iff_coeff_zero]; simp
      have hI_le : I ≤ coordVarIdeal K (Set.univ : Set σ) :=
        sup_le (le_coordVarIdeal_univ_of_isHomogeneous_ne_top hp_hom Ideal.IsPrime.ne_top')
          ((Ideal.span_singleton_le_iff_mem _).mpr hXi_mem)
      have : Nontrivial (MvPolynomial σ K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
        (ne_top_of_le_ne_top (isMaximal_coordVarIdeal_univ K σ).ne_top hI_le)
      have hdrop := ringKrullDim_quotient_sup_span_X_add_one hp_hom hi
      rw [← Module.supportDim_quotient_eq_ringKrullDim I,
        ← zModuleDim_spec K σ (MvPolynomial σ K ⧸ I),
        ← zModuleDim_quotient_eq_ringKrullDim σ, hd] at hdrop
      have hdim_I : zModuleDim K σ (MvPolynomial σ K ⧸ I) = d' := by
        have heq := Nat.cast_injective (R := WithBot ℕ∞) (by simpa using hdrop :
          ((zModuleDim K σ (MvPolynomial σ K ⧸ I) + 1 : ℕ) : WithBot ℕ∞) = ((d' + 1 : ℕ) : _))
        omega
      let 𝒩 := quotientZGradedPiece (zGradedPiece K σ) I; let _ := quotientZDecomposition hI_hom
      have hN_neg : ∀ c < 0, 𝒩 c = ⊥ := fun c hc ↦ by
        dsimp only [𝒩]; rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hc, Submodule.map_bot]
      obtain ⟨GN, hGN_pos, hGN_eq⟩ := exists_hilbertSerre_of_prime_bound σ hN_neg
        (fun q hq_prime hq_hom hq_le ↦
          ih (zModuleDim K σ (MvPolynomial σ K ⧸ q)) (by omega) q hq_prime hq_hom rfl)
      rw [hdim_I] at hGN_eq
      let 𝒬 := quotientZGradedPiece (zGradedPiece K σ) p
      let _ := quotientZDecomposition hp_hom; let _ := shiftZDecomposition 𝒬 1
      have h𝒬_neg : ∀ c < 0, 𝒬 c = ⊥ := fun c hc ↦ by
        dsimp only [𝒬]; rw [quotientZGradedPiece_apply, zGradedPiece_of_neg hc, Submodule.map_bot]
      have hex := zHilbertPowerSeries_eq_add_of_exact
        (𝒰 := shiftZGradedPiece 𝒬 1) (ℳ := 𝒬) (𝒩 := 𝒩)
        (f := (mulXQuotientMap p i).restrictScalars K)
        (g := (Submodule.factor (le_sup_left : p ≤ I)).restrictScalars K)
        (mulXQuotientMap_injective hi) (Submodule.factor_surjective le_sup_left)
        (exact_mulXQuotientMap_submoduleFactor p i)
        (fun _ _ hy ↦ mulXQuotientMap_mem_quotientZGradedPiece p i hy)
        (fun _ _ hy ↦ submoduleFactor_mem_quotientZGradedPiece_sup_span_X p i hy)
      have hshift1 : zHilbertPowerSeries K (shiftZGradedPiece 𝒬 1) =
          PowerSeries.X * zHilbertPowerSeries K 𝒬 := by
        simpa using zHilbertPowerSeries_shiftZGradedPiece_natCast h𝒬_neg 1
      rw [hshift1] at hex
      have h1X_mul : (1 - PowerSeries.X : PowerSeries ℤ) * zHilbertPowerSeries K 𝒬 =
          zHilbertPowerSeries K 𝒩 := by
        rw [sub_mul, one_mul]
        exact (congrArg (· - PowerSeries.X * zHilbertPowerSeries K 𝒬) hex).trans
          (add_sub_cancel_left _ _)
      refine ⟨GN, hGN_pos, ?_⟩
      change ((1 - PowerSeries.X : PowerSeries ℤ) ^ (d' + 1)) * zHilbertPowerSeries K 𝒬 = _
      rw [pow_succ, mul_assoc, h1X_mul, hGN_eq]

section HilbertSerreModule

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M] [Nontrivial M]
  {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ]

/-- **Hilbert–Serre numerator theorem**: for a nontrivial finitely generated nonnegatively
$\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)` over `[Field K] [Finite σ]`,
`((1 - X) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ = hilbertSerreNumerator K σ ℳ`. -/
theorem hilbertSerreNumerator_spec (hneg : ∀ d < 0, ℳ d = ⊥) :
    ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) * zHilbertPowerSeries K ℳ =
      (hilbertSerreNumerator K σ ℳ : PowerSeries ℤ) := by
  obtain ⟨G, _, hG_eq⟩ := exists_hilbertSerre_of_prime_bound σ hneg
    (fun q hq_prime hq_hom _ ↦ exists_hilbertSerre_quotient_prime σ _ q hq_prime hq_hom rfl)
  rwa [eq_hilbertSerreNumerator_of_mul_eq hG_eq]

/-- Rational Hilbert–Serre expansion `zHilbertPowerSeries K ℳ = hilbertSerreNumerator K σ ℳ *
(mk 1) ^ zModuleDim K σ M` in `PowerSeries ℤ`. -/
theorem zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow
    (hneg : ∀ d < 0, ℳ d = ⊥) :
    zHilbertPowerSeries K ℳ =
      (hilbertSerreNumerator K σ ℳ : PowerSeries ℤ) *
        (PowerSeries.mk 1) ^ zModuleDim K σ M := by
  rw [← one_mul (zHilbertPowerSeries K ℳ),
    ← PowerSeries.mk_one_pow_mul_one_sub_X_pow (zModuleDim K σ M), mul_assoc,
    hilbertSerreNumerator_spec σ hneg, mul_comm]

/-- **Positive multiplicity**: `(hilbertSerreNumerator K σ ℳ).eval 1 > 0` for nontrivial `(M, ℳ)`.
-/
theorem eval_one_hilbertSerreNumerator_pos (hneg : ∀ d < 0, ℳ d = ⊥) :
    0 < (hilbertSerreNumerator K σ ℳ).eval 1 := by
  obtain ⟨G, hG_pos, hG_eq⟩ := exists_hilbertSerre_of_prime_bound σ hneg
    (fun q hq_prime hq_hom _ ↦ exists_hilbertSerre_quotient_prime σ _ q hq_prime hq_hom rfl)
  rwa [eq_hilbertSerreNumerator_of_mul_eq hG_eq]

/-- Existence and uniqueness of the Hilbert–Serre numerator polynomial with `G.eval 1 > 0`. -/
theorem exists_unique_hilbertSerreNumerator (hneg : ∀ d < 0, ℳ d = ⊥) :
    ∃! G : Polynomial ℤ, ((1 - PowerSeries.X : PowerSeries ℤ) ^ zModuleDim K σ M) *
      zHilbertPowerSeries K ℳ = (G : PowerSeries ℤ) ∧ 0 < G.eval 1 :=
  ⟨hilbertSerreNumerator K σ ℳ, ⟨hilbertSerreNumerator_spec σ hneg,
    eval_one_hilbertSerreNumerator_pos σ hneg⟩,
    fun _ ⟨hG, _⟩ ↦ (eq_hilbertSerreNumerator_of_mul_eq hG).symm⟩

end HilbertSerreModule
end HilbertSerreField

/-! ### 3. Uliczka's positivity theorem and Krull-dimension upper bound -/

section UliczkaPositivity

private lemma eq_mk_one_pow_of_mul_one_sub_X_pow {F : PowerSeries ℤ} {k : ℕ}
    (h : F * (1 - PowerSeries.X) ^ k = 1) : F = (PowerSeries.mk 1) ^ k := by
  rw [← mul_one F, ← PowerSeries.one_sub_X_pow_mul_mk_one_pow k, ← mul_assoc, h, one_mul]

private lemma lmap_decompose_symm_mem {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : ℤ → Submodule K N} [DirectSum.Decomposition 𝒩]
    (φ : ∀ d : ℤ, ℳ d →ₗ[K] 𝒩 d) {d : ℤ} {x : M} (hx : x ∈ ℳ d) :
    (DirectSum.decomposeLinearEquiv 𝒩).symm
      (DirectSum.lmap φ (DirectSum.decomposeLinearEquiv ℳ x)) ∈ 𝒩 d := by
  have hdec : DirectSum.decomposeLinearEquiv ℳ x = DirectSum.of (fun c ↦ ↥(ℳ c)) d ⟨x, hx⟩ :=
    DirectSum.decompose_of_mem ℳ hx
  let y : ↥(𝒩 d) := φ d ⟨x, hx⟩
  have hsymm : (DirectSum.decomposeLinearEquiv 𝒩).symm (DirectSum.of (fun c ↦ ↥(𝒩 c)) d y) =
      (y : N) := (DirectSum.decomposeLinearEquiv 𝒩).injective <| by
    rw [LinearEquiv.apply_symm_apply]; exact (DirectSum.decompose_of_mem 𝒩 y.property).symm
  rw [hdec, DirectSum.lmap_of, hsymm]; exact y.property

private lemma exists_graded_linearEquiv_of_finrank_eq {K M N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : ℤ → Submodule K N} [DirectSum.Decomposition 𝒩]
    [∀ d : ℤ, Module.Finite K (ℳ d)] [∀ d : ℤ, Module.Finite K (𝒩 d)]
    (hdim : ∀ d : ℤ, Module.finrank K (ℳ d) = Module.finrank K (𝒩 d)) :
    ∃ e : M ≃ₗ[K] N, ∀ (d : ℤ) (x : M), x ∈ ℳ d ↔ e x ∈ 𝒩 d := by
  let ePiece (d : ℤ) : ℳ d ≃ₗ[K] 𝒩 d := LinearEquiv.ofFinrankEq (ℳ d) (𝒩 d) (hdim d)
  let fDS := DirectSum.lmap fun d ↦ (ePiece d).toLinearMap
  let gDS := DirectSum.lmap fun d ↦ (ePiece d).symm.toLinearMap
  let eDS : (⨁ d : ℤ, ℳ d) ≃ₗ[K] (⨁ d : ℤ, 𝒩 d) :=
    LinearEquiv.ofLinearMap fDS gDS (by ext d y; simp [fDS, gDS]) (by ext d x; simp [fDS, gDS])
  let e : M ≃ₗ[K] N :=
    (DirectSum.decomposeLinearEquiv ℳ).trans (eDS.trans (DirectSum.decomposeLinearEquiv 𝒩).symm)
  refine ⟨e, fun d x ↦ ⟨fun hx ↦ lmap_decompose_symm_mem (fun c ↦ (ePiece c).toLinearMap) hx,
    fun hex ↦ ?_⟩⟩
  rw [← e.symm_apply_apply x]
  exact lmap_decompose_symm_mem (fun c ↦ (ePiece c).symm.toLinearMap) hex

private lemma poly_coe_mul_eq_sum_sigma {q : Polynomial ℤ} (hq : q.HasNonnegCoeffs)
    (S : PowerSeries ℤ) :
    (q : PowerSeries ℤ) * S =
      ∑ p : Σ s : Fin (q.natDegree + 1), Fin ((q.coeff s).toNat),
        PowerSeries.X ^ (p.1 : ℕ) * S := by
  rw [Fintype.sum_sigma]
  have hinner : ∀ s : Fin (q.natDegree + 1),
      (∑ _ : Fin ((q.coeff s).toNat), PowerSeries.X ^ (s : ℕ) * S) =
        (q.coeff s) • (PowerSeries.X ^ (s : ℕ) * S) := fun s ↦ by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul,
      Int.toNat_of_nonneg (hq s)]
  simp_rw [hinner, ← smul_mul_assoc, ← Finset.sum_mul]
  congr 1; ext n; rw [Polynomial.coeff_coe, map_sum]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩
      (fun s _ hs ↦ by
        have hne : n ≠ (s : ℕ) := fun h ↦ hs (Fin.ext h.symm)
        simp [PowerSeries.coeff_X_pow, hne])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp [PowerSeries.coeff_X_pow]
  · rw [Finset.sum_eq_zero (fun s _ ↦ by
      have hne : n ≠ (s : ℕ) := by have := s.isLt; omega
      simp [PowerSeries.coeff_X_pow, hne]), q.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma sSup_eq_top_of_forall_nat {S : Set ℕ∞} (h : ∀ m : ℕ, (m : ℕ∞) ∈ S) :
    sSup S = ⊤ := by
  cases hs : sSup S with
  | top => rfl
  | coe m =>
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := hs ▸ le_sSup (h (m + 1))
    exact absurd (Nat.cast_le.mp hle) (by omega)

private lemma isHilbertDecomposition_le_sSup_laurent {K : Type*} (σ : Type*) {M : Type*}
    [Field K] [Finite σ] [AddCommGroup M] [Module K M] (ℳ : ℤ → Submodule K M) {r : ℕ}
    {ρ : Fin r → GradedAlgRetract (zGradedPiece K σ)} {s : Fin r → ℤ}
    (hH : IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s) :
    decompHilbertDepth ρ ≤ sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧
      LaurentSeries.HasNonnegCoeffs
        (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
          zHilbertPoincareSeries K ℳ)} := by
  cases r with
  | zero =>
    obtain ⟨e, _⟩ := hH; have : Subsingleton M := e.toEquiv.subsingleton
    rw [decompHilbertDepth_zero, top_le_iff]
    exact sSup_eq_top_of_forall_nat fun m ↦ ⟨m, rfl, by simp⟩
  | succ r' =>
    obtain ⟨i₀, -, hi₀_min⟩ :=
      Finset.exists_min_image Finset.univ (fun i : Fin (r' + 1) ↦ (ρ i).zRank)
        Finset.univ_nonempty
    let e₀ : ℕ := (ρ i₀).zRank
    have he₀_le : ∀ i : Fin (r' + 1), e₀ ≤ (ρ i).zRank := fun i ↦ hi₀_min i (Finset.mem_univ i)
    have hdepth : decompHilbertDepth ρ = (e₀ : ℕ∞) := by
      rw [decompHilbertDepth_eq_iInf]
      refine le_antisymm
        ((iInf_le _ i₀).trans_eq (ρ i₀).mvPolyGradedDepth_retractModule_zGradedPiece)
        (le_iInf fun i ↦ ?_)
      rw [(ρ i).mvPolyGradedDepth_retractModule_zGradedPiece]; exact Nat.cast_le.mpr (he₀_le i)
    rw [hdepth]; refine le_sSup ⟨e₀, rfl, ?_⟩
    rw [zHilbertPoincareSeries_of_isHilbertDecomposition hH, Finset.mul_sum]
    refine LaurentSeries.HasNonnegCoeffs.sum Finset.univ fun i _ ↦ ?_
    have hretract_series : zHilbertPowerSeries K (ρ i).piece = (PowerSeries.mk 1) ^ (ρ i).zRank :=
      eq_mk_one_pow_of_mul_one_sub_X_pow (zHilbertPowerSeries_retract_piece_mul (ρ i))
    have hrank_eq : (ρ i).zRank = e₀ + ((ρ i).zRank - e₀) := by have := he₀_le i; omega
    have hpow_cancel :
        ((1 - PowerSeries.X : PowerSeries ℤ) ^ e₀) * zHilbertPowerSeries K (ρ i).piece =
          (PowerSeries.mk 1) ^ ((ρ i).zRank - e₀) := by
      conv_lhs =>
        rw [hretract_series, hrank_eq, pow_add, ← mul_assoc,
          PowerSeries.one_sub_X_pow_mul_mk_one_pow, one_mul]
    rw [← mul_left_comm, LaurentSeries.one_sub_single_pow_mul_coe_powerSeries,
      LaurentSeries.hasNonnegCoeffs_single_one_mul_iff,
      LaurentSeries.hasNonnegCoeffs_coe_powerSeries_iff, hpow_cancel]
    exact PowerSeries.hasNonnegCoeffs_mk_one.pow _

variable {K : Type*} (σ : Type*) {M : Type*} [Field K] [Finite σ]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]

private lemma le_zHilbertDepth_and_le_zModuleDim_of_powerSeries_nonneg [Nontrivial M]
    {ℳ : ℤ → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] (hneg : ∀ d < 0, ℳ d = ⊥) {e : ℕ}
    (he : (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * zHilbertPowerSeries K ℳ).HasNonnegCoeffs) :
    e ≤ zModuleDim K σ M ∧ (e : ℕ∞) ≤ zHilbertDepth σ ℳ := by
  cases nonempty_fintype σ
  let d : ℕ := zModuleDim K σ M; let G : Polynomial ℤ := hilbertSerreNumerator K σ ℳ
  have hG_pos : 0 < G.eval 1 := eval_one_hilbertSerreNumerator_pos σ hneg
  have he_le_d : e ≤ d :=
    PowerSeries.le_of_one_sub_X_pow_mul_hasNonnegCoeffs
      hG_pos (hilbertSerreNumerator_spec σ hneg) he
  refine ⟨he_le_d, ?_⟩
  let k : ℕ := d - e; have hek : e + k = d := by omega
  have hF_eq : ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * zHilbertPowerSeries K ℳ =
      (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k := by
    rw [zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow σ hneg,
      show zModuleDim K σ M = e + k from hek.symm, pow_add]
    calc ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
          ((G : PowerSeries ℤ) * ((PowerSeries.mk 1) ^ e * (PowerSeries.mk 1) ^ k))
        = (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k *
            (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * (PowerSeries.mk 1) ^ e) := by ring
      _ = (G : PowerSeries ℤ) * (PowerSeries.mk 1) ^ k := by
            rw [PowerSeries.one_sub_X_pow_mul_mk_one_pow, mul_one]
  obtain ⟨P, hP_nn, hP_sum⟩ :=
    PowerSeries.exists_nonneg_poly_sum_of_hasNonnegCoeffs hG_pos (hF_eq ▸ he)
  have hd_le_card : d ≤ Fintype.card σ := zModuleDim_le_card K σ M
  have hex_Z : ∀ ℓ : Fin (k + 1), ∃ Z : Finset σ, Z.card = e + (ℓ : ℕ) := fun ℓ ↦ by
    obtain ⟨Z, -, hZ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset σ))
      (by rw [Finset.card_univ]; omega : e + (ℓ : ℕ) ≤ _)
    exact ⟨Z, hZ⟩
  choose Z hZ_card using hex_Z
  let ρ₀ : Fin (k + 1) → GradedAlgRetract (zGradedPiece K σ) := fun ℓ ↦
    coordGradedAlgRetract K (zGradedPiece K σ) monomial_coeff_mem_zGradedPiece (Z ℓ)
  have hρ₀_depth : ∀ ℓ : Fin (k + 1),
      mvPolyGradedDepth K σ (ρ₀ ℓ).RetractModule = ((e + (ℓ : ℕ) : ℕ) : ℕ∞) := fun ℓ ↦ by
    rw [mvPolyGradedDepth_coordGradedAlgRetract, hZ_card ℓ]
  have hρ₀_rank : ∀ ℓ : Fin (k + 1), (ρ₀ ℓ).zRank = e + (ℓ : ℕ) := fun ℓ ↦
    Nat.cast_injective (R := ℕ∞)
      ((ρ₀ ℓ).mvPolyGradedDepth_retractModule_zGradedPiece.symm.trans (hρ₀_depth ℓ))
  have hρ₀_series : ∀ ℓ : Fin (k + 1),
      zHilbertPowerSeries K (ρ₀ ℓ).piece = (PowerSeries.mk 1) ^ (e + (ℓ : ℕ)) := fun ℓ ↦
    hρ₀_rank ℓ ▸ eq_mk_one_pow_of_mul_one_sub_X_pow (zHilbertPowerSeries_retract_piece_mul (ρ₀ ℓ))
  let Idx := Σ (ℓ : Fin (k + 1)) (s : Fin ((P ℓ).natDegree + 1)), Fin (((P ℓ).coeff s).toNat)
  let r : ℕ := Fintype.card Idx; let eqv : Fin r ≃ Idx := (Fintype.equivFin Idx).symm
  let ρ : Fin r → GradedAlgRetract (zGradedPiece K σ) := fun i ↦ ρ₀ (eqv i).1
  let s : Fin r → ℤ := fun i ↦ (((eqv i).2.1 : ℕ) : ℤ)
  let 𝒲 : ℤ → Submodule K (∀ i : Fin r, (ρ i).RetractModule) :=
    piZGradedPiece fun i ↦ shiftZGradedPiece (ρ i).piece (s i)
  let _ : ∀ i : Fin r, DirectSum.Decomposition (shiftZGradedPiece (ρ i).piece (s i)) :=
    fun i ↦ shiftZDecomposition (ρ i).piece (s i)
  let _ : DirectSum.Decomposition 𝒲 := piZDecomposition _
  let _ : ∀ c : ℤ, Module.Finite K (ℳ c) := moduleFinite_zGradedPiece σ ℳ
  have hfin_W : ∀ c : ℤ, Module.Finite K (𝒲 c) := fun c ↦ by
    let ePi : 𝒲 c ≃ₗ[K] ∀ i : Fin r, shiftZGradedPiece (ρ i).piece (s i) c :=
      { toFun := fun y i ↦ ⟨y.val i, mem_piZGradedPiece_iff.mp y.property i⟩
        invFun := fun y ↦ ⟨fun i ↦ (y i).val, mem_piZGradedPiece_iff.mpr fun i ↦ (y i).property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv ePi.symm
  have hseries_eq : zHilbertPowerSeries K ℳ = zHilbertPowerSeries K 𝒲 := by
    rw [zHilbertPowerSeries_piZGradedPiece]
    have hshift_i : ∀ i : Fin r, zHilbertPowerSeries K (shiftZGradedPiece (ρ i).piece (s i)) =
        PowerSeries.X ^ ((eqv i).2.1 : ℕ) * (PowerSeries.mk 1) ^ (e + ((eqv i).1 : ℕ)) := fun i ↦ by
      rw [zHilbertPowerSeries_shiftZGradedPiece_natCast (fun c hc ↦ (ρ i).piece_of_neg hc),
        hρ₀_series (eqv i).1]
    simp_rw [hshift_i]
    rw [Equiv.sum_comp eqv fun p : Idx ↦
      PowerSeries.X ^ (p.2.1 : ℕ) * (PowerSeries.mk 1) ^ (e + (p.1 : ℕ)), Fintype.sum_sigma]
    simp_rw [← poly_coe_mul_eq_sum_sigma (hP_nn _)]
    rw [zHilbertPowerSeries_eq_hilbertSerreNumerator_mul_mk_one_pow σ hneg,
      show zModuleDim K σ M = k + e by omega, pow_add, ← mul_assoc, hP_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [add_comm e (ℓ : ℕ), pow_add, mul_assoc]
  have hdim_eq : ∀ c : ℤ, Module.finrank K (ℳ c) = Module.finrank K (𝒲 c) := fun c ↦ by
    by_cases hc : c < 0
    · have hW_bot : 𝒲 c = ⊥ := eq_bot_iff.mpr fun y hy ↦ (Submodule.mem_bot K).mpr <| funext
        fun i ↦ by
          have hyi : y i ∈ (ρ i).piece (c - s i) := mem_piZGradedPiece_iff.mp hy i
          have hcs : c - s i < 0 := by have : 0 ≤ s i := Nat.cast_nonneg _; omega
          rwa [(ρ i).piece_of_neg hcs, Submodule.mem_bot] at hyi
      rw [hneg c hc, hW_bot, finrank_bot, finrank_bot]
    · rw [← Int.toNat_of_nonneg (not_lt.mp hc)]
      have hcoeff := congrArg (PowerSeries.coeff c.toNat) hseries_eq
      rw [coeff_zHilbertPowerSeries, coeff_zHilbertPowerSeries] at hcoeff
      exact Nat.cast_injective hcoeff
  obtain ⟨eLin, heLin⟩ := exists_graded_linearEquiv_of_finrank_eq hdim_eq
  have hHD : IsHilbertDecomposition (zGradedPiece K σ) ℳ ρ s :=
    ⟨eLin, fun c x ↦ (heLin c x).trans mem_piZGradedPiece_iff⟩
  refine le_trans ?_ hHD.le_zHilbertDepth
  rw [decompHilbertDepth_eq_iInf]; refine le_iInf fun i ↦ ?_
  rw [hρ₀_depth (eqv i).1]; exact Nat.cast_le.mpr (Nat.le_add_right e _)

private lemma le_zModuleDim_and_le_zHilbertDepth_of_laurent_nonneg [Nontrivial M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (zGradedPiece K σ) ℳ] {e : ℕ}
    (he : LaurentSeries.HasNonnegCoeffs
      (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
        zHilbertPoincareSeries K ℳ)) :
    e ≤ zModuleDim K σ M ∧ (e : ℕ∞) ≤ zHilbertDepth σ ℳ := by
  obtain ⟨d₀, hd₀⟩ := exists_zGradedPiece_eq_bot_of_lt σ ℳ
  let ℳ' := shiftZGradedPiece ℳ (-d₀)
  let _ : DirectSum.Decomposition ℳ' := shiftZDecomposition ℳ (-d₀)
  have hneg' : ∀ d < 0, ℳ' d = ⊥ := fun d hd ↦ by
    dsimp only [ℳ']; rw [shiftZGradedPiece_apply]; exact hd₀ (d - -d₀) (by omega)
  have he' :
      (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * zHilbertPowerSeries K ℳ').HasNonnegCoeffs :=
    by
      rw [← LaurentSeries.hasNonnegCoeffs_coe_powerSeries_iff,
        ← LaurentSeries.one_sub_single_pow_mul_coe_powerSeries,
        coe_zHilbertPowerSeries_eq_zHilbertPoincareSeries (K := K) hneg',
        zHilbertPoincareSeries_shiftZGradedPiece K ℳ (-d₀), ← mul_left_comm,
        LaurentSeries.hasNonnegCoeffs_single_one_mul_iff]
      exact he
  obtain ⟨hle_dim, hle_hd⟩ := le_zHilbertDepth_and_le_zModuleDim_of_powerSeries_nonneg σ hneg' he'
  rw [zHilbertDepth_shiftZGradedPiece] at hle_hd
  exact ⟨hle_dim, hle_hd⟩

/-- **Uliczka's positivity theorem** (Laurent series form): for any finitely generated
$\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)` over `[Field K] [Finite σ]`,
`zHilbertDepth σ ℳ` equals the supremum in `ℕ∞` of `e : ℕ` for which
`((1 - X) ^ e) * zHilbertPoincareSeries K ℳ` has nonnegative Laurent coefficients. -/
theorem zHilbertDepth_eq_sSup_laurentSeries (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    zHilbertDepth σ ℳ = sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧
      LaurentSeries.HasNonnegCoeffs
        (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
          zHilbertPoincareSeries K ℳ)} := by
  rcases subsingleton_or_nontrivial M with hsub | hnt
  · rw [zHilbertDepth_of_subsingleton, eq_comm]
    exact sSup_eq_top_of_forall_nat fun m ↦ ⟨m, rfl, by simp⟩
  · refine le_antisymm (sSup_le ?_) (sSup_le ?_)
    · rintro _ ⟨_, _, _, hH, rfl⟩; exact isHilbertDecomposition_le_sSup_laurent σ ℳ hH
    · rintro _ ⟨e, rfl, he⟩
      exact (le_zModuleDim_and_le_zHilbertDepth_of_laurent_nonneg σ ℳ he).2

/-- **Uliczka's positivity theorem** (formal power-series form): when `ℳ d = ⊥` for all `d < 0`,
`zHilbertDepth σ ℳ` equals the supremum in `ℕ∞` of `e : ℕ` for which
`((1 - X) ^ e) * zHilbertPowerSeries K ℳ` has nonnegative coefficients. -/
theorem zHilbertDepth_eq_sSup_powerSeries {ℳ : ℤ → Submodule K M}
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ]
    (hneg : ∀ d < 0, ℳ d = ⊥) :
    zHilbertDepth σ ℳ = sSup {d : ℕ∞ | ∃ e : ℕ, d = e ∧
      (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * zHilbertPowerSeries K ℳ).HasNonnegCoeffs} := by
  rw [zHilbertDepth_eq_sSup_laurentSeries σ ℳ]
  congr 1; ext d; refine exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
  rw [← coe_zHilbertPowerSeries_eq_zHilbertPoincareSeries (K := K) hneg,
    LaurentSeries.one_sub_single_pow_mul_coe_powerSeries,
    LaurentSeries.hasNonnegCoeffs_coe_powerSeries_iff]

/-- When `M` is nontrivial, the supremum in Uliczka's positivity theorem is a finite maximum
attained at some `e ≤ zModuleDim K σ M`. -/
theorem exists_max_zHilbertDepth_of_nontrivial [Nontrivial M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    ∃ e : ℕ, e ≤ zModuleDim K σ M ∧ zHilbertDepth σ ℳ = e ∧
      LaurentSeries.HasNonnegCoeffs
        (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) *
          zHilbertPoincareSeries K ℳ) := by
  classical
  let P : ℕ → Prop := fun e ↦ LaurentSeries.HasNonnegCoeffs
    (((1 - HahnSeries.single 1 (1 : ℤ) : LaurentSeries ℤ) ^ e) * zHilbertPoincareSeries K ℳ)
  have hP0 : P 0 := fun c ↦ by
    rw [pow_zero, one_mul, coeff_zHilbertPoincareSeries σ ℳ c]; exact Nat.cast_nonneg _
  have hP_bdd : ∀ e : ℕ, P e → e ≤ zModuleDim K σ M := fun e he ↦
    (le_zModuleDim_and_le_zHilbertDepth_of_laurent_nonneg σ ℳ he).1
  let S : Finset ℕ := (Finset.Iic (zModuleDim K σ M)).filter P
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le _), hP0⟩
  let e_max : ℕ := S.max' ⟨0, h0S⟩
  obtain ⟨he_le_dim, he_P⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)
  refine ⟨e_max, Finset.mem_Iic.mp he_le_dim, ?_, he_P⟩
  rw [zHilbertDepth_eq_sSup_laurentSeries σ ℳ]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨e_max, rfl, he_P⟩)
  rintro _ ⟨e, rfl, he⟩
  exact Nat.cast_le.mpr
    (Finset.le_max' S e (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hP_bdd e he), he⟩))

/-- For any nontrivial finitely generated $\mathbb{Z}$-graded `MvPolynomial σ K`-module `(M, ℳ)`
over `[Field K] [Finite σ]`, `zHilbertDepth σ ℳ ≤ zModuleDim K σ M`. -/
theorem zHilbertDepth_le_zModuleDim [Nontrivial M] (ℳ : ℤ → Submodule K M)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (zGradedPiece K σ) ℳ] :
    zHilbertDepth σ ℳ ≤ (zModuleDim K σ M : ℕ∞) := by
  obtain ⟨e, he_le, he_eq, _⟩ := exists_max_zHilbertDepth_of_nontrivial σ ℳ
  exact he_eq ▸ Nat.cast_le.mpr he_le

end UliczkaPositivity

/-! ### 4. Hilbert depth of the maximal ideal and concrete witnesses over $\mathbb{Q}$ -/

section MaximalIdealHilbertDepth

private lemma coeff_zero_one_sub_X_pow (e : ℕ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_sub, map_one,
    PowerSeries.constantCoeff_X, sub_zero, one_pow]

private lemma coeff_one_one_sub_X_pow (e : ℕ) :
    PowerSeries.coeff 1 ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) = -(e : ℤ) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub, ih, mul_comm _ PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, coeff_zero_one_sub_X_pow]
    push_cast; ring

/-- Hilbert–Serre numerator of the polynomial ring `MvPolynomial σ K` equals `1`. -/
@[simp, grind =] theorem hilbertSerreNumerator_zGradedPiece (K σ : Type*) [Field K] [Finite σ] :
    hilbertSerreNumerator K σ (zGradedPiece K σ) = 1 := by
  cases nonempty_fintype σ; refine eq_hilbertSerreNumerator_of_mul_eq ?_
  rw [zModuleDim_self, mul_comm, zHilbertPowerSeries_zGradedPiece_mul, Polynomial.coe_one]

private lemma coarsen_coordVarIdeal_univ_eq (K σ : Type*) [CommRing K] :
    TauCeti.coarsenGrading (submoduleMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) totalIntDegree =
      submoduleZGradedPiece (zGradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ)) := by
  classical
  rw [coarsenMultigradedPiece_submoduleMultigradedPiece
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_multigradedPiece,
    coarsenMultigradedPiece_multigradedPiece]

/-- Hilbert–Serre numerator of `coordVarIdeal K Set.univ` equals `1 - (1 - X) ^ Fintype.card σ`. -/
theorem hilbertSerreNumerator_coordVarIdeal_univ (K σ : Type*) [Field K] [Fintype σ] [Nonempty σ] :
    hilbertSerreNumerator K σ (submoduleZGradedPiece (zGradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ))) = 1 - (1 - Polynomial.X) ^ Fintype.card σ := by
  refine eq_hilbertSerreNumerator_of_mul_eq ?_; rw [zModuleDim_coordVarIdeal_univ]
  let H := zHilbertPowerSeries K (submoduleZGradedPiece (zGradedPiece K σ)
    (coordVarIdeal K (Set.univ : Set σ)))
  calc ((1 - PowerSeries.X : PowerSeries ℤ) ^ Fintype.card σ) * H
      = (H + 1) * (1 - PowerSeries.X) ^ Fintype.card σ - (1 - PowerSeries.X) ^ Fintype.card σ := by
          ring
    _ = 1 - (1 - PowerSeries.X) ^ Fintype.card σ := by
          rw [zHilbertPowerSeries_coordVarIdeal_univ_add_one_mul]
    _ = (((1 - (1 - Polynomial.X) ^ Fintype.card σ : Polynomial ℤ)) : PowerSeries ℤ) := by simp

variable {K σ : Type*} [Field K] [Fintype σ]

private lemma zHilbertDepth_coordVarIdeal_univ_le [Nonempty σ] :
    zHilbertDepth σ
      (submoduleZGradedPiece (zGradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ))) ≤
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  let 𝔪 : Ideal (MvPolynomial σ K) := coordVarIdeal K (Set.univ : Set σ)
  let 𝔐 := submoduleZGradedPiece (zGradedPiece K σ) 𝔪
  have hhom := (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_zGradedPiece
  let _ : DirectSum.Decomposition 𝔐 := submoduleZDecomposition hhom
  have hneg : ∀ d < 0, 𝔐 d = ⊥ := fun d hd ↦ by
    dsimp only [𝔐]; rw [submoduleZGradedPiece_apply, zGradedPiece_of_neg hd, Submodule.comap_bot,
      LinearMap.ker_eq_bot.mpr Subtype.val_injective]
  rw [zHilbertDepth_eq_sSup_powerSeries σ hneg]; refine sSup_le ?_
  rintro _ ⟨e, rfl, he⟩; rw [Nat.cast_le]
  let n : ℕ := Fintype.card σ; have hn_pos : 1 ≤ n := Fintype.card_pos
  let H : PowerSeries ℤ := zHilbertPowerSeries K 𝔐
  have hH_add : H + 1 = (PowerSeries.mk 1) ^ n :=
    eq_mk_one_pow_of_mul_one_sub_X_pow (zHilbertPowerSeries_coordVarIdeal_univ_add_one_mul K σ)
  have hpow_n : (PowerSeries.mk 1 : PowerSeries ℤ) ^ n =
      (PowerSeries.mk 1 : PowerSeries ℤ) ^ ((n - 1) + 1) := by congr 1; omega
  have hc0 : PowerSeries.coeff 0 H = 0 := by
    have h0 := congrArg (PowerSeries.coeff 0) hH_add
    rw [map_add, hpow_n, PowerSeries.coeff_mk_one_pow] at h0
    simp only [zero_add, Nat.choose_self, Nat.cast_one, PowerSeries.coeff_one, ↓reduceIte] at h0
    omega
  have hc1 : PowerSeries.coeff 1 H = (n : ℤ) := by
    have h1 := congrArg (PowerSeries.coeff 1) hH_add
    rw [map_add, hpow_n, PowerSeries.coeff_mk_one_pow] at h1
    simp only [PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, add_zero] at h1
    have hch : n.choose (n - 1) = n := (Nat.choose_symm hn_pos).trans (Nat.choose_one_right n)
    rwa [show 1 + (n - 1) = n by omega, hch] at h1
  have hc2 : PowerSeries.coeff 2 H = ((n + 1).choose 2 : ℤ) := by
    have h2 := congrArg (PowerSeries.coeff 2) hH_add
    rw [map_add, hpow_n, PowerSeries.coeff_mk_one_pow] at h2
    simp only [PowerSeries.coeff_one, OfNat.ofNat_ne_zero, ↓reduceIte, add_zero] at h2
    have hch : (n + 1).choose (n - 1) = (n + 1).choose 2 := by
      rw [← show n + 1 - 2 = n - 1 by omega]; exact Nat.choose_symm (by omega : 2 ≤ n + 1)
    rwa [show 2 + (n - 1) = n + 1 by omega, hch] at h2
  have hquad_nn : 0 ≤ PowerSeries.coeff 2 (((1 - PowerSeries.X : PowerSeries ℤ) ^ e) * H) :=
    he.coeff_nonneg 2
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ) ^ e) *
      PowerSeries.coeff j H) 2] at hquad_nn
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    coeff_zero_one_sub_X_pow, coeff_one_one_sub_X_pow, hc0, hc1, hc2,
    mul_zero, add_zero, one_mul, neg_mul] at hquad_nn
  have hle_nat : e * n ≤ (n + 1).choose 2 :=
    Nat.cast_le.mp (by push_cast; omega : ((e * n : ℕ) : ℤ) ≤ ((n + 1).choose 2 : ℤ))
  rw [Nat.choose_two_right (n + 1), Nat.add_sub_cancel] at hle_nat
  have hmul2 : n * (2 * e) ≤ n * (n + 1) := calc
    n * (2 * e) = 2 * (e * n) := by ring
    _ ≤ 2 * ((n + 1) * n / 2) := Nat.mul_le_mul_left 2 hle_nat
    _ ≤ (n + 1) * n := Nat.mul_div_le ((n + 1) * n) 2
    _ = n * (n + 1) := mul_comm _ _
  have h2e : 2 * e ≤ n + 1 := Nat.le_of_mul_le_mul_left hmul2 hn_pos
  omega

/-- **Hilbert depth of the homogeneous maximal ideal**: for `[Field K] [Fintype σ] [Nonempty σ]`,
`zHilbertDepth` of `coordVarIdeal K Set.univ` equals `((Fintype.card σ + 1) / 2 : ℕ) = ⌈|σ| / 2⌉`.
-/
theorem zHilbertDepth_coordVarIdeal_univ_eq [Nonempty σ] :
    zHilbertDepth σ
      (submoduleZGradedPiece (zGradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ))) =
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let _ := submoduleDecomposition
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_multigradedPiece
  refine le_antisymm zHilbertDepth_coordVarIdeal_univ_le ?_
  rw [← stanleyDepth_coordVarIdeal_univ_eq (K := K), ← coarsen_coordVarIdeal_univ_eq K σ]
  exact (stanleyDepth_le_multigradedHilbertDepth _).trans
    (multigradedHilbertDepth_le_zHilbertDepth_coarsen _)

/-- Multigraded Hilbert depth $\mathrm{hdepth}_n(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$ of
`coordVarIdeal K Set.univ` over `[Field K] [Fintype σ] [Nonempty σ]`. -/
theorem multigradedHilbertDepth_coordVarIdeal_univ_eq [Nonempty σ] :
    multigradedHilbertDepth
      (submoduleMultigradedPiece (multigradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ))) =
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let _ := submoduleDecomposition
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_multigradedPiece
  refine le_antisymm ?_
    (stanleyDepth_coordVarIdeal_univ_eq.symm.trans_le (stanleyDepth_le_multigradedHilbertDepth _))
  exact (multigradedHilbertDepth_le_zHilbertDepth_coarsen _).trans_eq
    ((congrArg (zHilbertDepth σ) (coarsen_coordVarIdeal_univ_eq K σ)).trans
      zHilbertDepth_coordVarIdeal_univ_eq)

/-- $\mathbb{Z}$-graded Stanley depth $\mathrm{sdepth}_1(\mathfrak{m}) = \lceil |\sigma| / 2 \rceil$
of `coordVarIdeal K Set.univ` over `[Field K] [Fintype σ] [Nonempty σ]`. -/
theorem zStanleyDepth_coordVarIdeal_univ_eq [Nonempty σ] :
    zStanleyDepth σ
      (submoduleZGradedPiece (zGradedPiece K σ) (coordVarIdeal K (Set.univ : Set σ))) =
      (((Fintype.card σ + 1) / 2 : ℕ) : ℕ∞) := by
  classical
  let _ := submoduleZDecomposition
    (isMonomialIdeal_coordVarIdeal K (Set.univ : Set σ)).isHomogeneous_zGradedPiece
  refine le_antisymm
    ((zStanleyDepth_le_zHilbertDepth _).trans_eq zHilbertDepth_coordVarIdeal_univ_eq) ?_
  rw [← stanleyDepth_coordVarIdeal_univ_eq (K := K), ← coarsen_coordVarIdeal_univ_eq K σ]
  exact stanleyDepth_le_zStanleyDepth_coarsen _

end MaximalIdealHilbertDepth

section ConcreteWitnesses

/-- Concrete witness: `hilbertSerreNumerator` of `ℚ[X₀, X₁]` equals `1`. -/
theorem hilbertSerreNumerator_rat_fin_two :
    hilbertSerreNumerator ℚ (Fin 2) (zGradedPiece ℚ (Fin 2)) = 1 :=
  hilbertSerreNumerator_zGradedPiece ℚ (Fin 2)

/-- Concrete witness: `hilbertSerreNumerator` of `(X₀, X₁) ⊆ ℚ[X₀, X₁]` equals `2 * X - X ^ 2`. -/
theorem hilbertSerreNumerator_coordVarIdeal_univ_fin_two_rat :
    hilbertSerreNumerator ℚ (Fin 2) (submoduleZGradedPiece (zGradedPiece ℚ (Fin 2))
      (coordVarIdeal ℚ (Set.univ : Set (Fin 2)))) = 2 * Polynomial.X - Polynomial.X ^ 2 := by
  rw [hilbertSerreNumerator_coordVarIdeal_univ, Fintype.card_fin]; ring

/-- Concrete witness: over `ℚ[X₀, X₁, X₂]`, `zHilbertDepth` of `(X₀, X₁, X₂)` equals `2`. -/
theorem zHilbertDepth_coordVarIdeal_univ_fin_three_rat :
    zHilbertDepth (Fin 3) (submoduleZGradedPiece (zGradedPiece ℚ (Fin 3))
      (coordVarIdeal ℚ (Set.univ : Set (Fin 3)))) = 2 := by
  rw [zHilbertDepth_coordVarIdeal_univ_eq]; norm_num

/-- Sharpness of `[Nonempty σ]`: on `Empty`, `coordVarIdeal ℚ Set.univ = ⊥` has depth `⊤`. -/
theorem zHilbertDepth_coordVarIdeal_univ_empty_rat :
    zHilbertDepth Empty (submoduleZGradedPiece (zGradedPiece ℚ Empty)
      (coordVarIdeal ℚ (Set.univ : Set Empty))) = ⊤ := by
  have hbot : coordVarIdeal ℚ (Set.univ : Set Empty) = ⊥ := by
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Empty), coordVarIdeal_empty]
  have : Subsingleton ↥(coordVarIdeal ℚ (Set.univ : Set Empty)) := by rw [hbot]; infer_instance
  exact zHilbertDepth_of_subsingleton Empty _

end ConcreteWitnesses

end MvPolynomial
