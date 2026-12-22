module

public import PaperLib.NumberTheory.Multiquadratic.Signature

import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Biquadratic
import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Regulator
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Subfield-Integer Lattices and $2$-Power Conductor Containment in Multiquadratic Fields

For a Galois number field $K / \mathbb{Q}$ with quadratic subfield set $\mathcal{Q}(K)$
(`TauCeti.Multiquadratic.quadraticSubfields ℚ K`), this module defines the additive subfield-integer
sum lattice $S(K) := \sum_{F \in \mathcal{Q}(K)} \mathcal{O}_F \subseteq \mathcal{O}_K$
(`subfieldIntegerSum K`) and the multiplicatively generated subring
$R_{\mathrm{sub}}(K) := \mathbb{Z}\bigl[\bigcup_{F \in \mathcal{Q}(K)} \mathcal{O}_F\bigr]
\subseteq \mathcal{O}_K$ (`subfieldIntegerSubring K`), establishes membership characterizations,
low-degree evaluations, and $\mathbb{Q}$-isomorphism transport, and proves $2^{n-1}$-conductor
containment $2^{n-1} \mathcal{O}_K \subseteq S(K)$, full $\mathbb{Z}$-rank $2^n$, and finiteness of
$\mathcal{O}_K / S(K)$ for every multiquadratic number field $K$ of degree $2^n$ ($n \ge 1$).

## Main declarations

- `TauCeti.Multiquadratic.subfieldIntegerSum`, `TauCeti.Multiquadratic.subfieldIntegerSubring`,
  `TauCeti.Multiquadratic.subfieldIntegerSum_def`,
  `TauCeti.Multiquadratic.subfieldIntegerSubring_def`,
  `TauCeti.Multiquadratic.mem_subfieldIntegerSum_iff`,
  `TauCeti.Multiquadratic.subfieldIntegerSum_le_subfieldIntegerSubring`,
  `TauCeti.Multiquadratic.map_subfieldIntegerSum`,
  `TauCeti.Multiquadratic.map_subfieldIntegerSubring`: $S(K)$, $R_{\mathrm{sub}}(K)$, membership,
  inclusion, and $\mathbb{Q}$-isomorphism transport.
- `TauCeti.Multiquadratic.two_pow_smul_mem_subfieldIntegerSum`,
  `TauCeti.Multiquadratic.two_pow_smul_top_le_subfieldIntegerSum`,
  `TauCeti.Multiquadratic.finrank_subfieldIntegerSum`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum_pos`,
  `TauCeti.Multiquadratic.cardQuot_subfieldIntegerSum_ne_zero`: $2^{n-1}$-conductor containment,
  full $\mathbb{Z}$-rank $2^n$, and positivity of $[\mathcal{O}_K : S(K)]$.
-/

public section

open IntermediateField Module NumberField
open scoped NumberField Pointwise

namespace TauCeti.Multiquadratic

/-! ### 1. Subfield-integer sum lattices and multiplicatively generated subrings -/

section SubfieldIntegerLattices

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

/-- The $\mathbb{Z}$-submodule $S(K) := \sum_{F \in \mathcal{Q}(K)} \mathcal{O}_F \subseteq
\mathcal{O}_K$ spanned by the embedded rings of integers of all quadratic intermediate fields of a
Galois number field $K / \mathbb{Q}$. -/
@[expose] noncomputable def subfieldIntegerSum : Submodule ℤ (𝓞 K) :=
  ⨆ F ∈ quadraticSubfields ℚ K,
    LinearMap.range (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.toLinearMap

/-- Definitional expansion of `subfieldIntegerSum`. -/
theorem subfieldIntegerSum_def :
    subfieldIntegerSum K =
      ⨆ F ∈ quadraticSubfields ℚ K,
        LinearMap.range (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.toLinearMap :=
  rfl

/-- The $\mathbb{Z}$-subalgebra $R_{\mathrm{sub}}(K) := \mathbb{Z}\bigl[\bigcup_{F \in
\mathcal{Q}(K)} \mathcal{O}_F\bigr] \subseteq \mathcal{O}_K$ generated multiplicatively by the
rings of integers of all quadratic intermediate fields of $K / \mathbb{Q}$. -/
@[expose] noncomputable def subfieldIntegerSubring : Subalgebra ℤ (𝓞 K) :=
  ⨆ F ∈ quadraticSubfields ℚ K,
    (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.range

/-- Definitional expansion of `subfieldIntegerSubring`. -/
theorem subfieldIntegerSubring_def :
    subfieldIntegerSubring K =
      ⨆ F ∈ quadraticSubfields ℚ K,
        (RingOfIntegers.mapRingHom F.val.toRingHom).toIntAlgHom.range :=
  rfl

variable {K}

/-- Every algebraic integer of a quadratic subfield $F \in \mathcal{Q}(K)$ maps into
`subfieldIntegerSum K`. -/
theorem mapRingHom_mem_subfieldIntegerSum {F : IntermediateField ℚ K}
    (hF : F ∈ quadraticSubfields ℚ K) (y : 𝓞 F) :
    RingOfIntegers.mapRingHom F.val.toRingHom y ∈ subfieldIntegerSum K :=
  Submodule.mem_iSup_of_mem F (Submodule.mem_iSup_of_mem hF ⟨y, rfl⟩)

/-- Every algebraic integer of a quadratic subfield $F \in \mathcal{Q}(K)$ maps into
`subfieldIntegerSubring K`. -/
theorem mapRingHom_mem_subfieldIntegerSubring {F : IntermediateField ℚ K}
    (hF : F ∈ quadraticSubfields ℚ K) (y : 𝓞 F) :
    RingOfIntegers.mapRingHom F.val.toRingHom y ∈ subfieldIntegerSubring K :=
  (le_iSup₂ (f := fun (E : IntermediateField ℚ K) (_ : E ∈ quadraticSubfields ℚ K) ↦
    (RingOfIntegers.mapRingHom E.val.toRingHom).toIntAlgHom.range) F hF) ⟨y, rfl⟩

/-- An algebraic integer belongs to `subfieldIntegerSum K` if and only if it is the sum of embedded
integers chosen from each quadratic subfield in `quadraticSubfields ℚ K`. -/
@[simp]
theorem mem_subfieldIntegerSum_iff (x : 𝓞 K) :
    x ∈ subfieldIntegerSum K ↔
      ∃ f : ∀ F ∈ quadraticSubfields ℚ K, 𝓞 F,
        x = ∑ F ∈ (quadraticSubfields ℚ K).attach,
          RingOfIntegers.mapRingHom F.val.val.toRingHom (f F.val F.property) := by
  constructor
  · intro hx; rw [subfieldIntegerSum_def] at hx
    refine Submodule.iSup_induction _ (motive := fun z ↦ ∃ f : ∀ F ∈ quadraticSubfields ℚ K, 𝓞 F,
        z = ∑ F ∈ (quadraticSubfields ℚ K).attach,
          RingOfIntegers.mapRingHom F.val.val.toRingHom (f F.val F.property))
      hx (fun F y hy ↦ ?_) ⟨fun _ _ ↦ 0, by simp⟩ (fun a b ⟨fa, hfa⟩ ⟨fb, hfb⟩ ↦
        ⟨fun E hE ↦ fa E hE + fb E hE, by
          simp_rw [hfa, hfb, ← Finset.sum_add_distrib, map_add]⟩)
    classical
    by_cases hF : F ∈ quadraticSubfields ℚ K
    · rw [iSup_pos hF] at hy; obtain ⟨z, rfl⟩ := hy
      refine ⟨fun E _ ↦ if h : E = F then h ▸ z else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨F, hF⟩ (fun ⟨E, _⟩ _ hne ↦ by
        simp [show E ≠ F from fun h ↦ hne (Subtype.ext h)]) (by simp)]; simp
    · rw [iSup_neg hF, Submodule.mem_bot] at hy; exact ⟨fun _ _ ↦ 0, by simp [hy]⟩
  · rintro ⟨f, rfl⟩; exact sum_mem fun F _ ↦ mapRingHom_mem_subfieldIntegerSum F.property
      (f F.val F.property)

/-- The additive sum lattice $S(K)$ is contained in the multiplicatively generated subring
$R_{\mathrm{sub}}(K)$. -/
theorem subfieldIntegerSum_le_subfieldIntegerSubring :
    subfieldIntegerSum K ≤ (subfieldIntegerSubring K).toSubmodule := by
  refine iSup₂_le fun F hF ↦ ?_; rintro _ ⟨y, rfl⟩; exact mapRingHom_mem_subfieldIntegerSubring hF y

/-- When $[K : \mathbb{Q}] = 1$, `subfieldIntegerSum K = ⊥`. -/
theorem subfieldIntegerSum_eq_bot_of_finrank_eq_one (hK : finrank ℚ K = 1) :
    subfieldIntegerSum K = ⊥ := by
  simp [subfieldIntegerSum, quadraticSubfields_eq_empty_of_finrank_eq_one hK]

/-- When $[K : \mathbb{Q}] = 1$, `subfieldIntegerSubring K = ⊥`. -/
theorem subfieldIntegerSubring_eq_bot_of_finrank_eq_one (hK : finrank ℚ K = 1) :
    subfieldIntegerSubring K = ⊥ := by
  simp [subfieldIntegerSubring, quadraticSubfields_eq_empty_of_finrank_eq_one hK]

/-- When $[K : \mathbb{Q}] = 2$, `subfieldIntegerSum K = ⊤`. -/
theorem subfieldIntegerSum_eq_top_of_finrank_eq_two (hK : finrank ℚ K = 2) :
    subfieldIntegerSum K = ⊤ := by
  rw [eq_top_iff]; rintro x -
  have htop : (⊤ : IntermediateField ℚ K) ∈ quadraticSubfields ℚ K :=
    (mem_quadraticSubfields_iff _).mpr (IntermediateField.finrank_top'.trans hK)
  convert mapRingHom_mem_subfieldIntegerSum htop
    (RingOfIntegers.mapRingEquiv IntermediateField.topEquiv.symm.toRingEquiv x) using 1
  exact RingOfIntegers.ext (by simp)

/-- When $[K : \mathbb{Q}] = 2$, `subfieldIntegerSubring K = ⊤`. -/
theorem subfieldIntegerSubring_eq_top_of_finrank_eq_two (hK : finrank ℚ K = 2) :
    subfieldIntegerSubring K = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ subfieldIntegerSum_le_subfieldIntegerSubring
    (by rw [subfieldIntegerSum_eq_top_of_finrank_eq_two hK]; trivial)

private lemma map_quadraticSubfield_mem {K' : Type*} [Field K'] [NumberField K'] [IsGalois ℚ K']
    (e : K ≃ₐ[ℚ] K') {F : IntermediateField ℚ K} (hF : F ∈ quadraticSubfields ℚ K) :
    F.map e.toAlgHom ∈ quadraticSubfields ℚ K' :=
  (mem_quadraticSubfields_iff _).mpr <| (LinearEquiv.finrank_eq
    (equivMap F e.toAlgHom).toLinearEquiv).symm.trans ((mem_quadraticSubfields_iff F).mp hF)

private lemma map_subfieldIntegerSum_le {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [IsGalois ℚ L₁]
    [Field L₂] [NumberField L₂] [IsGalois ℚ L₂] (e : L₁ ≃ₐ[ℚ] L₂) :
    (subfieldIntegerSum L₁).map
      (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.toLinearMap ≤
      subfieldIntegerSum L₂ := by
  rw [Submodule.map_le_iff_le_comap]; refine iSup₂_le fun F hF ↦ ?_; rintro _ ⟨y, rfl⟩
  refine (show _ ∈ subfieldIntegerSum L₂ from ?_)
  convert mapRingHom_mem_subfieldIntegerSum (map_quadraticSubfield_mem e hF)
    (RingOfIntegers.mapRingEquiv (equivMap F e.toAlgHom).toRingEquiv y) using 1
  exact RingOfIntegers.ext (by simp)

/-- Transport of `subfieldIntegerSum` along a $\mathbb{Q}$-algebra equivalence
$K \simeq_{\mathbb{Q}} K'$. -/
theorem map_subfieldIntegerSum {K' : Type*} [Field K'] [NumberField K'] [IsGalois ℚ K']
    (e : K ≃ₐ[ℚ] K') :
    (subfieldIntegerSum K).map
        (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.toLinearMap =
      subfieldIntegerSum K' :=
  le_antisymm (map_subfieldIntegerSum_le e) fun x hx ↦ Submodule.mem_map.mpr
    ⟨_, map_subfieldIntegerSum_le e.symm (Submodule.mem_map.mpr ⟨x, hx, rfl⟩),
      RingOfIntegers.ext (by simp)⟩

private lemma map_subfieldIntegerSubring_le {L₁ L₂ : Type*} [Field L₁] [NumberField L₁]
    [IsGalois ℚ L₁] [Field L₂] [NumberField L₂] [IsGalois ℚ L₂] (e : L₁ ≃ₐ[ℚ] L₂) :
    (subfieldIntegerSubring L₁).map
      (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.toAlgHom ≤
      subfieldIntegerSubring L₂ := by
  rw [Subalgebra.map_le]; refine iSup₂_le fun F hF ↦ ?_; rintro _ ⟨y, rfl⟩
  refine (show _ ∈ subfieldIntegerSubring L₂ from ?_)
  convert mapRingHom_mem_subfieldIntegerSubring (map_quadraticSubfield_mem e hF)
    (RingOfIntegers.mapRingEquiv (equivMap F e.toAlgHom).toRingEquiv y) using 1
  exact RingOfIntegers.ext (by simp)

/-- Transport of `subfieldIntegerSubring` along a $\mathbb{Q}$-algebra equivalence
$K \simeq_{\mathbb{Q}} K'$. -/
theorem map_subfieldIntegerSubring {K' : Type*} [Field K'] [NumberField K'] [IsGalois ℚ K']
    (e : K ≃ₐ[ℚ] K') :
    (subfieldIntegerSubring K).map
        (RingOfIntegers.mapRingEquiv e.toRingEquiv).toIntAlgEquiv.toAlgHom =
      subfieldIntegerSubring K' :=
  le_antisymm (map_subfieldIntegerSubring_le e) fun x hx ↦ Subalgebra.mem_map.mpr
    ⟨_, map_subfieldIntegerSubring_le e.symm (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩),
      RingOfIntegers.ext (by simp)⟩

end SubfieldIntegerLattices

/-! ### 2. $2$-power conductor containment and full rank
( (a)) -/

section ConductorContainment

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

private lemma quadraticSubfields_nonempty_of_pow (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    (quadraticSubfields ℚ K).Nonempty := by
  refine Finset.card_pos.mp ?_
  have : 2 ≤ 2 ^ n := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hn)
  rw [card_quadraticSubfields hexp, hdeg]; omega

/-- **$2$-power conductor containment (elementwise form).** In a multiquadratic number field $K$
of degree $2^n$ ($n \ge 1$), $2^{n-1} x \in S(K)$ for every $x \in \mathcal{O}_K$. -/
theorem two_pow_smul_mem_subfieldIntegerSum (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) (x : 𝓞 K) :
    (2 ^ (n - 1) : ℤ) • x ∈ subfieldIntegerSum K := by
  obtain ⟨F₀, hF₀⟩ := quadraticSubfields_nonempty_of_pow hexp hdeg hn
  let trF (F : IntermediateField ℚ K) : 𝓞 F :=
    ⟨Algebra.trace F K (x : K), Algebra.isIntegral_trace (RingOfIntegers.isIntegral_coe x)⟩
  have heq : (2 ^ (n - 1) : ℤ) • x =
      (∑ F ∈ (quadraticSubfields ℚ K).attach,
        RingOfIntegers.mapRingHom F.val.val.toRingHom (trF F.val)) -
      (((2 ^ (n - 1) - 1 : ℕ) : ℤ) * Algebra.trace ℤ (𝓞 K) x) • (1 : 𝓞 K) := by
    apply RingOfIntegers.ext
    have hsum : algebraMap (𝓞 K) K (∑ F ∈ (quadraticSubfields ℚ K).attach,
        RingOfIntegers.mapRingHom F.val.val.toRingHom (trF F.val)) =
        ∑ F ∈ quadraticSubfields ℚ K, algebraMap F K (Algebra.trace F K (x : K)) := by
      rw [map_sum]
      conv_lhs =>
        arg 2; ext F; rw [← RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.mapRingHom_apply]
      exact Finset.sum_attach (quadraticSubfields ℚ K)
        fun F ↦ algebraMap F K (Algebra.trace F K (x : K))
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_sub, map_zsmul,
      map_zsmul, map_one, ← RingOfIntegers.coe_eq_algebraMap, hsum,
      ← sum_trace_quadraticSubfields hexp hn hdeg (x : K), ← Algebra.coe_trace_int x,
      map_intCast]
    push_cast [nsmul_eq_mul, zsmul_eq_mul]; ring
  rw [heq]
  exact sub_mem (sum_mem fun F _ ↦ mapRingHom_mem_subfieldIntegerSum F.property (trF F.val))
    (Submodule.smul_mem _ _ (by simpa using mapRingHom_mem_subfieldIntegerSum hF₀ 1))

/-- **$2$-power conductor containment ( (a)).** In a
multiquadratic number field $K / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$),
$2^{n-1} \mathcal{O}_K \subseteq S(K) \subseteq \mathcal{O}_K$. -/
theorem two_pow_smul_top_le_subfieldIntegerSum (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    (2 ^ (n - 1) : ℤ) • (⊤ : Submodule ℤ (𝓞 K)) ≤ subfieldIntegerSum K := by
  rintro _ ⟨x, -, rfl⟩; exact two_pow_smul_mem_subfieldIntegerSum hexp hdeg hn x

/-- **Full $\mathbb{Z}$-rank of `subfieldIntegerSum`
( (a)).** In a multiquadratic number field $K / \mathbb{Q}$
of degree $2^n$ ($n \ge 1$), the free $\mathbb{Z}$-module $S(K)$ has rank
$2^n = [K: \mathbb{Q}]$. -/
theorem finrank_subfieldIntegerSum (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    finrank ℤ (subfieldIntegerSum K) = 2 ^ n := by
  apply le_antisymm
  · exact (Submodule.finrank_le (subfieldIntegerSum K)).trans (by rw [RingOfIntegers.rank, hdeg])
  · let f : 𝓞 K →ₗ[ℤ] subfieldIntegerSum K :=
      ⟨⟨fun x ↦ ⟨(2 ^ (n - 1) : ℤ) • x, two_pow_smul_mem_subfieldIntegerSum hexp hdeg hn x⟩,
        fun x y ↦ Subtype.ext (smul_add _ x y)⟩, fun r x ↦ Subtype.ext (smul_comm _ r x)⟩
    simpa [RingOfIntegers.rank, hdeg] using LinearMap.finrank_le_finrank_of_injective (f := f)
      fun x y hxy ↦ smul_right_injective (𝓞 K) (pow_ne_zero _ (by omega)) (congrArg Subtype.val hxy)

/-- In a multiquadratic number field $K / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$), the additive
quotient $\mathcal{O}_K / S(K)$ is finite, so `(subfieldIntegerSum K).cardQuot` is strictly
positive. -/
theorem cardQuot_subfieldIntegerSum_pos (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    0 < (subfieldIntegerSum K).cardQuot := by
  let I : Ideal (𝓞 K) := Ideal.span {((2 ^ (n - 1) : ℕ) : 𝓞 K)}
  have : Finite (𝓞 K ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I
    (by rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]; exact pow_ne_zero _ (by omega))
  have hle : I.restrictScalars ℤ ≤ subfieldIntegerSum K := fun _ hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    simpa [zsmul_eq_mul] using two_pow_smul_mem_subfieldIntegerSum hexp hdeg hn y
  have : Finite (𝓞 K ⧸ I.restrictScalars ℤ) := ‹Finite (𝓞 K ⧸ I)›
  have : Finite (𝓞 K ⧸ subfieldIntegerSum K) :=
    Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)
  rw [Submodule.cardQuot_apply]; exact Nat.card_pos

/-- Corollary of `cardQuot_subfieldIntegerSum_pos`: `(subfieldIntegerSum K).cardQuot ≠ 0`. -/
theorem cardQuot_subfieldIntegerSum_ne_zero (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hdeg : finrank ℚ K = 2 ^ n) (hn : 1 ≤ n) :
    (subfieldIntegerSum K).cardQuot ≠ 0 :=
  (cardQuot_subfieldIntegerSum_pos hexp hdeg hn).ne'

end ConductorContainment

end TauCeti.Multiquadratic
