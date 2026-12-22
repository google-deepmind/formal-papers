module

public import PaperLib.LinearAlgebra.LinearSet.Evasive

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import PaperLib.LinearAlgebra.Projectivization.CubicSubfieldPlane
import PaperLib.LinearAlgebra.Projectivization.EvasiveFourSpace
import PaperLib.LinearAlgebra.Projectivization.EvenDegreePlane
import PaperLib.LinearAlgebra.Projectivization.FrobeniusShiftPlane
import PaperLib.LinearAlgebra.Projectivization.OddDegreePlane
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Pi

/-!
# Scattered Planes, $(2, 3)$-Evasive Four-Spaces, and Rank-$(m + 2)$ Subspaces

This module develops field-reduction bounds, base cases, hypothesis-sharpness refutations, and
existence theorems under standard Lean axioms for $1$-scattered $(m + 2)$-dimensional
$F$-subspaces of $E^3$ and $(2, 3)$-evasive $8$-dimensional $F$-subspaces of $E^4$ over a field
extension $E / F$ of degree $m = [E : F]$:

1. **Base cases, field-reduction sharpness, and joint non-vacuity**:
   For $m = 1$, `stdFieldSubspace F E 3` gives a $1$-scattered $3$-dimensional $F$-subspace of
   $E^3$ (`Projectivization.exists_isHScattered_one_finrank_add_two_of_finrank_eq_one`).
   Conversely, a general field-reduction rank bound $2 \dim_F U \le 3 [E : F]$ valid whenever
   $2 \le [E : F]$ refutes the existence of $1$-scattered $(m + 2)$-dimensional subspaces in $E^3$
   for $m = 2$ and $m = 3$, and elementary dimension counting refutes $(2, 3)$-evasive
   $8$-dimensional subspaces of $E^4$ for $m = 1$ and $m = 2$. We also verify joint non-vacuity on
   $(\mathbb{F}_2, \mathbb{F}_{2^4})$
   (`Projectivization.exists_scatteredPlaneWitness_galoisField_two_four`).
2. **Existence theorems (proved unconditionally under standard Lean axioms)**:
   - `Projectivization.bartoliMarinoNeri_exists_isEvasive_two_three` (Bartoli–Marino–Neri,
     *Ann. Mat. Pura Appl.* 202 (2023), no. 1, 115–142, Proposition 4.9): existence of a
     $(2, 3)$-evasive $8$-dimensional $F$-subspace of $E^4$ when $[E : F] = 4$ and
     $|F| = 2^{2e+1}$, proved via
     `PaperLib.Projectivization.exists_isEvasive_two_three_finrank_eight_of_char_two`.
   - `Projectivization.alfaranoBorelloNeriRavagnani_exists_isHScattered_one`
     (Alfarano–Borello–Neri–Ravagnani, *J. Combin. Theory Ser. A* 192 (2022), 105658,
     Theorem 6.7): existence of a $1$-scattered $(m + 2)$-dimensional $F$-subspace of $E^3$ for
     finite extensions $E / F$ with $m = [E : F] \ge 4$ and $m \not\equiv 3, 5 \pmod{6}$, proved
     by combining `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_even`
     (even degree $m = 2 t \ge 4$) and
     `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_mod_three_eq_one`
     ($m \equiv 1 \pmod{3}$, $m \ge 4$).
   - `Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one`
     (Lia–Longobardi–Marino–Trombetti, *SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598,
     Theorem 3.5): existence of a $1$-scattered $(m + 2)$-dimensional $F$-subspace of $E^3$ for
     finite extensions $E / F$ of odd degree $m = [E : F] \ge 5$ satisfying $|F| \ge 4$ or
     $3 \nmid m$, proved by combining
     `PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_four_le_card`
     ($|F| \ge 4$, $m \ge 5$) and `PaperLib.Projectivization.frobShiftSubmodule`
     ($|F| \in \{2, 3\}$, odd $m \ge 5$, $3 \nmid m$), complemented by congruence consequences for
     $m \equiv 1 \pmod{6}$ and even $m \ge 4$.

## Main definitions

None.

## Main results

* `Projectivization.exists_isHScattered_one_finrank_add_two_of_finrank_eq_one`
* `Projectivization.not_exists_isHScattered_one_finrank_add_two_of_finrank_eq_two`
* `Projectivization.not_exists_isHScattered_one_finrank_add_two_of_finrank_eq_three`
* `Projectivization.not_exists_isEvasive_two_three_finrank_eight_of_finrank_eq_one`
* `Projectivization.not_exists_isEvasive_two_three_finrank_eight_of_finrank_eq_two`
* `Projectivization.exists_scatteredPlaneWitness_galoisField_two_four`
* `Projectivization.bartoliMarinoNeri_exists_isEvasive_two_three`
* `Projectivization.alfaranoBorelloNeriRavagnani_exists_isHScattered_one`
* `Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one`
* `Projectivization.exists_isHScattered_one_finrank_add_two_of_mod_six_eq_one`
* `Projectivization.exists_isHScattered_one_finrank_add_two_of_even`

## References

* G. N. Alfarano, M. Borello, A. Neri, and A. Ravagnani, *Linear cutting blocking sets and minimal
  codes in the rank metric*, *J. Combin. Theory Ser. A* 192 (2022), 105658, Theorem 6.7,
  doi:10.1016/j.jcta.2022.105658.
* D. Bartoli, M. Giulietti, G. Marino, and O. Polverino, *Maximum scattered linear sets and
  complete caps in Galois spaces*, *Combinatorica* 38 (2018), no. 2, 255–278, Theorem 1.2,
  doi:10.1007/s00493-016-3531-6.
* D. Bartoli, G. Marino, and A. Neri, *New MRD codes from linear cutting blocking sets*,
  *Ann. Mat. Pura Appl. (4)* 202 (2023), no. 1, 115–142, Proposition 4.9,
  doi:10.1007/s10231-022-01234-6.
* S. Lia, G. Longobardi, G. Marino, and R. Trombetti, *Short rank-metric codes and scattered
  subspaces*, *SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598, Theorem 3.5,
  doi:10.1137/23M1574749.
* Yang Xu, Haibin Kan, Guangyue Han, *$r$-Minimal Codes with Respect to Rank Metric*,
  arXiv:2408.15592 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

/-! ### 1. Field-Reduction Bound, Base Cases, Sharpness, and Non-Vacuity -/

private lemma mul_finrank_le_of_isHScattered_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hm : 2 ≤ Module.finrank F E)
    {U : Submodule F (Fin 3 → E)} (hU : IsHScattered E 1 U) :
    2 * Module.finrank F U ≤ 3 * Module.finrank F E := by
  by_contra hlt
  push Not at hlt
  have _ : Module.Finite F (Fin 3 → E) := inferInstance
  let n : ℕ := Module.finrank F U
  let m : ℕ := Module.finrank F E
  let b := Module.finBasis F U
  let G : (Fin n → E) →ₗ[E] (Fin 3 → E) :=
    { toFun := fun c ↦ ∑ i : Fin n, c i • (b i : Fin 3 → E)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let K : Submodule E (Fin n → E) := LinearMap.ker G
  have hker_rk := LinearMap.finrank_range_add_finrank_ker G
  rw [Module.finrank_fin_fun] at hker_rk
  have hrk_le : Module.finrank E (LinearMap.range G) ≤ 3 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (R := E) (n := 3))
  have hK_E : n ≤ 3 + Module.finrank E K := by
    dsimp only [K]
    omega
  have hK_F : Module.finrank F (K.restrictScalars F) = m * Module.finrank E K :=
    (Module.finrank_mul_finrank F E K).symm
  have hmn_le : m * n ≤ 3 * m + Module.finrank F (K.restrictScalars F) := by
    rw [hK_F]
    calc m * n ≤ m * (3 + Module.finrank E K) := Nat.mul_le_mul_left m hK_E
      _ = 3 * m + m * Module.finrank E K := by ring
  obtain ⟨W, -, hW⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F E) (h := 2)
    (by rw [finrank_top]; exact hm)
  let w : Module.Basis (Fin 2) F W := (Module.finBasis F W).reindex (finCongr hW)
  let w₀ : E := (w 0 : E)
  let w₁ : E := (w 1 : E)
  let Wn : Submodule F (Fin n → E) := Submodule.pi Set.univ fun _ ↦ W
  let eWn : (Fin n → W) ≃ₗ[F] Wn :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i : E), fun i _ ↦ (f i).property⟩
      invFun := fun g i ↦ ⟨(g : Fin n → E) i, g.property i (Set.mem_univ i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hWn_dim : Module.finrank F Wn = 2 * n := by
    rw [← eWn.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      smul_eq_mul, hW, mul_comm]
  have _ : Module.Finite F (Fin n → E) := inferInstance
  have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq (K.restrictScalars F) Wn
  have hsup_le : Module.finrank F ↥((K.restrictScalars F) ⊔ Wn) ≤ m * n := by
    refine (Submodule.finrank_le _).trans_eq ?_
    rw [← Module.finrank_mul_finrank F E (Fin n → E), Module.finrank_fin_fun, mul_comm]
  have hinf_pos : 0 < Module.finrank F ↥((K.restrictScalars F) ⊓ Wn) := by omega
  have hinf_ne : (K.restrictScalars F) ⊓ Wn ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hinf_ne
  rcases hx_mem with ⟨hxK, hxWn⟩
  let c₀ : Fin n → F := fun i ↦ w.repr ⟨x i, hxWn i (Set.mem_univ i)⟩ 0
  let c₁ : Fin n → F := fun i ↦ w.repr ⟨x i, hxWn i (Set.mem_univ i)⟩ 1
  have hx_coord : ∀ i : Fin n, x i = algebraMap F E (c₀ i) * w₀ + algebraMap F E (c₁ i) * w₁ := by
    intro i
    have hsum := congrArg Subtype.val (w.sum_repr ⟨x i, hxWn i (Set.mem_univ i)⟩)
    rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul] at hsum
    simpa only [c₀, c₁, w₀, w₁, Algebra.smul_def] using hsum.symm
  let u₀ : Fin 3 → E := ∑ i : Fin n, c₀ i • (b i : Fin 3 → E)
  let u₁ : Fin 3 → E := ∑ i : Fin n, c₁ i • (b i : Fin 3 → E)
  have hu₀U : u₀ ∈ U := U.sum_mem fun i _ ↦ U.smul_mem (c₀ i) (b i).property
  have hu₁U : u₁ ∈ U := U.sum_mem fun i _ ↦ U.smul_mem (c₁ i) (b i).property
  have hw_eq : w₀ • u₀ + w₁ • u₁ = 0 := by
    have hGx : G x = 0 := hxK
    have hcalc : G x = w₀ • u₀ + w₁ • u₁ := by
      dsimp only [G, LinearMap.coe_mk, AddHom.coe_mk, u₀, u₁]
      calc ∑ i : Fin n, x i • (b i : Fin 3 → E)
          = ∑ i : Fin n, (w₀ • (c₀ i • (b i : Fin 3 → E)) +
              w₁ • (c₁ i • (b i : Fin 3 → E))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hx_coord i, add_smul, mul_comm (algebraMap F E (c₀ i)) w₀,
              mul_comm (algebraMap F E (c₁ i)) w₁, mul_smul, mul_smul, algebraMap_smul,
              algebraMap_smul]
        _ = w₀ • (∑ i : Fin n, c₀ i • (b i : Fin 3 → E)) +
              w₁ • (∑ i : Fin n, c₁ i • (b i : Fin 3 → E)) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.smul_sum]
    exact hcalc.symm.trans hGx
  have hw_li : LinearIndependent F (fun j : Fin 2 ↦ (w j : E)) :=
    w.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hw₁_ne : w₁ ≠ 0 := hw_li.ne_zero 1
  have hc_zero_of_sum : ∀ c : Fin n → F, ∑ i : Fin n, c i • (b i : Fin 3 → E) = 0 →
      ∀ i : Fin n, c i = 0 := by
    intro c hc i
    have hcU : ∑ j : Fin n, c j • b j = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero] using hc
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c hcU i
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu₀
    have hc₀ : ∀ i, c₀ i = 0 := hc_zero_of_sum c₀ hu₀
    have hwu₁ : w₁ • u₁ = 0 := by simpa [hu₀] using hw_eq
    have hu₁ : u₁ = 0 := (smul_eq_zero.mp hwu₁).resolve_left hw₁_ne
    have hc₁ : ∀ i, c₁ i = 0 := hc_zero_of_sum c₁ hu₁
    apply hx_ne
    ext i
    simp [hx_coord i, hc₀ i, hc₁ i]
  let M : Submodule E (Fin 3 → E) := E ∙ u₀
  have hM_dim : Module.finrank E M = 1 := finrank_span_singleton hu₀_ne
  have hu₀M : u₀ ∈ M := Submodule.mem_span_singleton_self u₀
  have hu₁M : u₁ ∈ M := by
    refine Submodule.mem_span_singleton.mpr ⟨-(w₁⁻¹ * w₀), ?_⟩
    calc (-(w₁⁻¹ * w₀)) • u₀ = w₁⁻¹ • (-(w₀ • u₀)) := by
          rw [neg_smul, smul_neg, smul_smul]
      _ = w₁⁻¹ • (w₁ • u₁) := by rw [← eq_neg_of_add_eq_zero_right hw_eq]
      _ = u₁ := by rw [smul_smul, inv_mul_cancel₀ hw₁_ne, one_smul]
  let f : Fin 2 → ↥((M.restrictScalars F) ⊓ U) := ![⟨u₀, hu₀M, hu₀U⟩, ⟨u₁, hu₁M, hu₁U⟩]
  have hf_li : LinearIndependent F f := by
    rw [Fintype.linearIndependent_iff]
    intro α hα j
    have hval : α 0 • u₀ + α 1 • u₁ = 0 := by
      have hsub := congrArg Subtype.val hα
      rw [Fin.sum_univ_two, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
        Submodule.coe_zero] at hsub
      exact hsub
    have hscaled : (algebraMap F E (α 0) * w₁ - algebraMap F E (α 1) * w₀) • u₀ = 0 := by
      have h0 : w₁ • (α 0 • u₀ + α 1 • u₁) = 0 := by rw [hval, smul_zero]
      calc (algebraMap F E (α 0) * w₁ - algebraMap F E (α 1) * w₀) • u₀
          = w₁ • (algebraMap F E (α 0) • u₀) - algebraMap F E (α 1) • (w₀ • u₀) := by
            rw [sub_smul, mul_comm (algebraMap F E (α 0)) w₁, mul_smul, mul_smul]
        _ = w₁ • (α 0 • u₀) + algebraMap F E (α 1) • (-(w₀ • u₀)) := by
            rw [sub_eq_add_neg, ← smul_neg, algebraMap_smul]
        _ = w₁ • (α 0 • u₀) + algebraMap F E (α 1) • (w₁ • u₁) := by
            rw [← eq_neg_of_add_eq_zero_right hw_eq]
        _ = w₁ • (α 0 • u₀ + α 1 • u₁) := by
            rw [smul_add, smul_comm (algebraMap F E (α 1)) w₁ u₁, algebraMap_smul]
        _ = 0 := h0
    have hcoeff : (-α 1) • w₀ + α 0 • w₁ = 0 := by
      have hE := (smul_eq_zero.mp hscaled).resolve_right hu₀_ne
      calc (-α 1) • w₀ + α 0 • w₁
          = -(algebraMap F E (α 1) * w₀) + algebraMap F E (α 0) * w₁ := by
            simp only [Algebra.smul_def, map_neg, neg_mul]
        _ = algebraMap F E (α 0) * w₁ - algebraMap F E (α 1) * w₀ := by ring
        _ = 0 := hE
    let β : Fin 2 → F := ![-α 1, α 0]
    have hcomb : ∑ k : Fin 2, β k • (w k : E) = 0 := by
      rw [Fin.sum_univ_two]
      exact hcoeff
    have h0 := Fintype.linearIndependent_iff.mp hw_li β hcomb 0
    have h1 := Fintype.linearIndependent_iff.mp hw_li β hcomb 1
    simp only [β, Matrix.cons_val_zero, neg_eq_zero] at h0
    simp only [β, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    fin_cases j <;> assumption
  have _ : Module.Finite F ↥((M.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have htwo_le : 2 ≤ Module.finrank F ↥((M.restrictScalars F) ⊓ U) := by
    simpa only [Fintype.card_fin] using hf_li.fintype_card_le_finrank
  have hle_one : Module.finrank F ↥((M.restrictScalars F) ⊓ U) ≤ 1 := hU.finrank_inf_le hM_dim
  omega

/-- Base case $m = 1$: for every degree-$1$ field extension $E / F$, the standard $F$-subgeometry
`stdFieldSubspace F E 3` is a $1$-scattered $([E : F] + 2)$-dimensional $F$-subspace of $E^3$. -/
theorem exists_isHScattered_one_finrank_add_two_of_finrank_eq_one
    (F E : Type*) [Field F] [Field E] [Algebra F E] (hm : Module.finrank F E = 1) :
    ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 :=
  ⟨stdFieldSubspace F E 3, isHScattered_stdFieldSubspace F E 3 1,
    by rw [finrank_stdFieldSubspace, hm]⟩

/-- Sharpness at $m = 2$: for every degree-$2$ field extension $E / F$, no $1$-scattered
$([E : F] + 2)$-dimensional $F$-subspace of $E^3$ exists. -/
theorem not_exists_isHScattered_one_finrank_add_two_of_finrank_eq_two
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hm : Module.finrank F E = 2) :
    ¬ ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 := by
  rintro ⟨U, hU, hdim⟩
  have hbound := mul_finrank_le_of_isHScattered_one (by omega) hU
  omega

/-- Sharpness at $m = 3$: for every degree-$3$ field extension $E / F$, no $1$-scattered
$([E : F] + 2)$-dimensional $F$-subspace of $E^3$ exists. -/
theorem not_exists_isHScattered_one_finrank_add_two_of_finrank_eq_three
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hm : Module.finrank F E = 3) :
    ¬ ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 := by
  rintro ⟨U, hU, hdim⟩
  have hbound := mul_finrank_le_of_isHScattered_one (by omega) hU
  omega

/-- Sharpness at $m = 1$ for $(2, 3)$-evasive $8$-spaces: when $[E : F] = 1$, no $8$-dimensional
$(2, 3)$-evasive $F$-subspace of $E^4$ exists. -/
theorem not_exists_isEvasive_two_three_finrank_eight_of_finrank_eq_one
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hm : Module.finrank F E = 1) :
    ¬ ∃ U : Submodule F (Fin 4 → E), IsEvasive E 2 3 U ∧ Module.finrank F U = 8 := by
  rintro ⟨U, -, hdim⟩
  have _ : Module.Finite F (Fin 4 → E) := inferInstance
  have hle : Module.finrank F U ≤ Module.finrank F (Fin 4 → E) := Submodule.finrank_le U
  have htop : Module.finrank F (Fin 4 → E) = 4 := by
    rw [← Module.finrank_mul_finrank F E (Fin 4 → E), hm, Module.finrank_fin_fun, one_mul]
  omega

/-- Sharpness at $m = 2$ for $(2, 3)$-evasive $8$-spaces: when $[E : F] = 2$, no $8$-dimensional
$(2, 3)$-evasive $F$-subspace of $E^4$ exists. -/
theorem not_exists_isEvasive_two_three_finrank_eight_of_finrank_eq_two
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (hm : Module.finrank F E = 2) :
    ¬ ∃ U : Submodule F (Fin 4 → E), IsEvasive E 2 3 U ∧ Module.finrank F U = 8 := by
  rintro ⟨U, hU, hdim⟩
  have _ : Module.Finite F (Fin 4 → E) := inferInstance
  have htop : Module.finrank F (Fin 4 → E) = 8 := by
    rw [← Module.finrank_mul_finrank F E (Fin 4 → E), hm, Module.finrank_fin_fun]
  have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq (hdim.trans htop.symm)
  obtain ⟨W, -, hW⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule E (Fin 4 → E)) (h := 2)
    (by rw [finrank_top, Module.finrank_fin_fun]; decide)
  have hinf := hU.finrank_inf_le hW
  rw [hUtop, inf_top_eq] at hinf
  have hW_dim : Module.finrank F (W.restrictScalars F) = Module.finrank F E * Module.finrank E W :=
    (Module.finrank_mul_finrank F E W).symm
  rw [hm, hW] at hW_dim
  omega

/-- Joint non-vacuity witness: the finite field extension `GaloisField 2 4 / ZMod 2` simultaneously
satisfies `[GaloisField 2 4 : ZMod 2] = 4`, `[GaloisField 2 4 : ZMod 2] % 6 ≠ 3`,
`[GaloisField 2 4 : ZMod 2] % 6 ≠ 5`, and `∃ e, Nat.card (ZMod 2) = 2 ^ (2 * e + 1)`. -/
theorem exists_scatteredPlaneWitness_galoisField_two_four :
    Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
      Module.finrank (ZMod 2) (GaloisField 2 4) % 6 ≠ 3 ∧
      Module.finrank (ZMod 2) (GaloisField 2 4) % 6 ≠ 5 ∧
      (∃ e : ℕ, Nat.card (ZMod 2) = 2 ^ (2 * e + 1)) := by
  have h4 : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 :=
    GaloisField.finrank 2 (by decide)
  refine ⟨h4, ?_, ?_, ⟨0, ?_⟩⟩
  · rw [h4]; decide
  · rw [h4]; decide
  · rw [Nat.card_zmod 2]; decide

/-! ### 2. Existence Theorems for $(2, 3)$-Evasive Four-Spaces and Scattered Planes -/

/-- **Bartoli–Marino–Neri $(2, 3)$-evasive $8$-space theorem** (D. Bartoli, G. Marino, and A. Neri,
*New MRD codes from linear cutting blocking sets*, *Ann. Mat. Pura Appl. (4)* 202 (2023), no. 1,
115–142, Proposition 4.9): for any finite field extension $E / F$ of degree $[E : F] = 4$ with
$|F| = 2^{2e+1}$, there exists a $(2, 3)$-evasive $8$-dimensional $F$-subspace $U \le E^4$. -/
theorem bartoliMarinoNeri_exists_isEvasive_two_three
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : Module.finrank F E = 4)
    (hq : ∃ e : ℕ, Nat.card F = 2 ^ (2 * e + 1)) :
    ∃ U : Submodule F (Fin 4 → E), IsEvasive E 2 3 U ∧ Module.finrank F U = 8 := by
  have _ : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  rcases hq with ⟨e, he⟩
  have hcharF : CharP F 2 := by
    let _ : Fintype F := Fintype.ofFinite F
    have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    have hdvd : ringChar F ∣ 2 ^ (2 * e + 1) := by
      rw [← he]
      obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
      rw [← Nat.card_eq_fintype_card] at hn
      rw [hn]
      exact dvd_pow_self (ringChar F) (Nat.pos_iff_ne_zero.mp (PNat.pos n))
    have h2 : ringChar F = 2 :=
      (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp (hprime.dvd_of_dvd_pow hdvd)
    rw [← h2]
    exact ringChar.charP F
  have hcharE : CharP E 2 := charP_of_injective_algebraMap (algebraMap F E).injective 2
  exact PaperLib.Projectivization.exists_isEvasive_two_three_finrank_eight_of_char_two
    F E hm hcharE

/-- **Alfarano–Borello–Neri–Ravagnani scattered-plane theorem** (G. N. Alfarano, M. Borello, A.
Neri, and A. Ravagnani, *Linear cutting blocking sets and minimal codes in the rank metric*,
*J. Combin. Theory Ser. A* 192 (2022), 105658, Theorem 6.7): for any finite field extension
$E / F$ of degree $m = [E : F] \ge 4$ satisfying $m \not\equiv 3, 5 \pmod{6}$, there exists a
$1$-scattered $(m + 2)$-dimensional $F$-subspace $U \le E^3$. -/
theorem alfaranoBorelloNeriRavagnani_exists_isHScattered_one
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : 4 ≤ Module.finrank F E)
    (hmod3 : Module.finrank F E % 6 ≠ 3)
    (hmod5 : Module.finrank F E % 6 ≠ 5) :
    ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 := by
  by_cases heven : Even (Module.finrank F E)
  · exact PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_even F E hm heven
  · have hmod3_eq : Module.finrank F E % 3 = 1 := by
      rw [Nat.not_even_iff_odd] at heven
      rcases heven with ⟨k, hk⟩
      omega
    exact PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_mod_three_eq_one
      F E hm hmod3_eq

/-! ### 3. Odd-Degree Scattered-Plane Theorem and Congruence Consequences -/

/-- **Lia–Longobardi–Marino–Trombetti odd-degree scattered-plane theorem** (S. Lia, G. Longobardi,
G. Marino, and R. Trombetti, *Short rank-metric codes and scattered subspaces*,
*SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598, Theorem 3.5, doi:10.1137/23M1574749): for any
finite field extension $E / F$ of odd degree $m = [E : F] \ge 5$ satisfying $|F| \ge 4$ or
$3 \nmid m$, there exists a $1$-scattered $(m + 2)$-dimensional $F$-subspace $U \le E^3$. -/
theorem liaLongobardiMarinoTrombetti_exists_isHScattered_one
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : 5 ≤ Module.finrank F E)
    (hodd : Odd (Module.finrank F E))
    (hqm : 4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E) :
    ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 := by
  by_cases hq4 : 4 ≤ Nat.card F
  · exact PaperLib.Projectivization.exists_isHScattered_one_finrank_add_two_of_four_le_card
      F E hq4 hm
  · have hm3 : ¬ 3 ∣ Module.finrank F E := hqm.resolve_left hq4
    have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
    have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
    have hq23 : Nat.card F = 2 ∨ Nat.card F = 3 := by omega
    rcases hq23 with hq2' | hq3'
    · exact ⟨PaperLib.Projectivization.frobShiftSubmodule F E,
        PaperLib.Projectivization.isHScattered_one_frobShiftSubmodule_of_card_two
          F E hq2' hodd hm3,
        PaperLib.Projectivization.finrank_frobShiftSubmodule F E⟩
    · exact ⟨PaperLib.Projectivization.frobShiftSubmodule F E,
        PaperLib.Projectivization.isHScattered_one_frobShiftSubmodule_of_card_three
          F E hq3' hodd hm3,
        PaperLib.Projectivization.finrank_frobShiftSubmodule F E⟩

/-- For any finite field extension $E / F$ of degree $m = [E : F] \ge 4$ with
$m \equiv 1 \pmod{6}$, there exists a $1$-scattered $(m + 2)$-dimensional $F$-subspace
$U \le E^3$ via `alfaranoBorelloNeriRavagnani_exists_isHScattered_one`. -/
theorem exists_isHScattered_one_finrank_add_two_of_mod_six_eq_one
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : 4 ≤ Module.finrank F E) (hmod : Module.finrank F E % 6 = 1) :
    ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 :=
  alfaranoBorelloNeriRavagnani_exists_isHScattered_one F E hm (by omega) (by omega)

/-- For any finite field extension $E / F$ of even degree $m = [E : F] \ge 4$, there exists a
$1$-scattered $(m + 2)$-dimensional $F$-subspace $U \le E^3$. -/
theorem exists_isHScattered_one_finrank_add_two_of_even
    (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : 4 ≤ Module.finrank F E) (heven : Even (Module.finrank F E)) :
    ∃ U : Submodule F (Fin 3 → E),
      IsHScattered E 1 U ∧ Module.finrank F U = Module.finrank F E + 2 := by
  rcases heven with ⟨k, hk⟩
  exact alfaranoBorelloNeriRavagnani_exists_isHScattered_one F E hm (by omega) (by omega)

end Projectivization
