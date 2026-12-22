module

public import PaperLib.Combinatorics.Design.ProjectiveArc.Basic

import PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Barlotti's Theorem on Planar Arcs and Maximal Planar Two-Intersection Theory

This module proves Barlotti's (1956) divisibility and unique extension theorems for
`((s + 1) * (q + 1), s + 2)`-arcs in `PG(2, q) = ℙ F (Fin 3 → F)` over a finite field `F` of
cardinality `q = Nat.card F`, together with the `{0, s + 2}` two-intersection characterization of
maximal planar arcs and extremal `maxProjectiveArcSize F 3 s` (`m^s(3, q)`) bounds:

1. **Barlotti's divisibility theorem (`dvd_of_isProjectiveArc_fin_three`)**:
   if `K` is an `((s + 1) * (q + 1), s + 2)`-arc in `ℙ F (Fin 3 → F)` with `0 < s < q - 2`, then
   `(s + 2) ∣ q`.
2. **Barlotti's unique extension theorem (`exists_unique_extension_of_isProjectiveArc_fin_three`)**:
   whenever `(s + 2) ∣ q`, any `((s + 1) * (q + 1), s + 2)`-arc `K` in `ℙ F (Fin 3 → F)` admits a
   unique point `X ∉ K` avoiding every secant line and lying on all `q + 1` tangent lines, yielding
   a unique maximal `((s + 1) * (q + 1) + 1, s + 2)`-arc `insert X K` extending `K`.
3. **Maximal planar dichotomy, point deletion, and extremal bounds**:
   every line of `PG(2, q)` meets a maximal planar arc of defect `s` in `0` or `s + 2` points
   (`ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three`), deleting any point leaves
   an `((s + 1) * (q + 1), s + 2)`-arc
   (`isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three`), non-divisibility forces
   `maxProjectiveArcSize F 3 s ≤ (s + 1) * (q + 1) - 1` (`maxProjectiveArcSize_le_of_not_dvd`), and
   divisibility plus `(s + 1) * (q + 1) ≤ maxProjectiveArcSize F 3 s` forces
   `maxProjectiveArcSize F 3 s = (s + 1) * (q + 1) + 1` (`maxProjectiveArcSize_eq_of_dvd_of_le`).

## Main results

* `PaperLib.Projectivization.dvd_of_isProjectiveArc_fin_three`: Barlotti's `(s + 2) ∣ q`
  divisibility theorem.
* `PaperLib.Projectivization.exists_unique_extension_of_isProjectiveArc_fin_three`: Barlotti's
  unique extension theorem to a maximal planar arc.
* `PaperLib.Projectivization.ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three`,
  `PaperLib.Projectivization.isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three`:
  maximal planar `{0, s + 2}` dichotomy and point deletion.
* `PaperLib.Projectivization.maxProjectiveArcSize_le_of_not_dvd`,
  `PaperLib.Projectivization.maxProjectiveArcSize_eq_of_dvd_of_le`: extremal `m^s(3, q)` bounds
  from Barlotti's divisibility and extension theorems.

## References

* A. Barlotti, *Sui {k; n}-archi di un piano lineare finito*, Boll. Un. Mat. Ital. (3) **11**
  (1956), 553–556.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`.
* P. Dembowski, *Finite Geometries*, Springer, 1968, `doi:10.1007/978-3-642-62012-6`.
* B. Segre, *Ovals in a Finite Projective Plane*, Canad. J. Math. **7** (1955), 414–416,
  `doi:10.4153/cjm-1955-045-x`.
* R. H. F. Denniston, *Some maximal arcs in finite projective planes*, J. Combin. Theory **6**
  (1969), 317–319, `doi:10.1016/s0021-9800(69)80095-5`.
* Tim L. Alderson, *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's
  Result*, arXiv:2511.06193 (2025) (source licensed under CC BY 4.0).
-/

public section

open Projectivization
open scoped LinearAlgebra.Projectivization

namespace PaperLib.Projectivization

private lemma card_filter_eq_ncard {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card = {x : α | P x}.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext x; simp

private lemma finite_subspace (F : Type*) [Field F] [Finite F] (k : ℕ) :
    Finite (Projectivization.Subspace F (Fin k → F)) := by
  have : Finite (Fin k → F) := Module.finite_of_finite F
  exact Finite.of_injective (SetLike.coe : Projectivization.Subspace F (Fin k → F) →
    Set (ℙ F (Fin k → F)))
    SetLike.coe_injective

section BarlottiPlanar

variable {F : Type*} [Field F] [Finite F]

/-- **Barlotti's divisibility theorem (1956)**: if `K` is an `((s + 1) * (q + 1), s + 2)`-arc in
`ℙ F (Fin 3 → F)` with `0 < s` and `s < q - 2`, then `(s + 2) ∣ q`. -/
theorem dvd_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2)
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2)) :
    (s + 2) ∣ Nat.card F := by
  classical
  by_contra hndvd
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  let Kcf := Finset.univ.filter fun Q : ℙ F (Fin 3 → F) ↦ Q ∉ K
  obtain ⟨hKcf, hS₁, hS₂⟩ := external_moment_identities_fin_three hK Kcf (fun Q ↦ by simp [Kcf])
  let eFn : ℙ F (Fin 3 → F) → ℕ := fun Q ↦
    {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H ∧ Q ∈ H}.ncard
  let q := Nat.card F
  let m := s + 2
  let k := q / m
  let r := q % m
  have hm_lt_q : m < q := by omega
  have hk_ge : 1 ≤ k := Nat.div_pos hm_lt_q.le (by omega)
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hr_lt : r < m := Nat.mod_lt q (by omega)
  have hqr : m * k + r = q := Nat.div_add_mod q m
  have hb₀_eq := ncard_externals_of_isProjectiveArc_fin_three hK
  set b₀ := {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H}.ncard
  have hvar : (0 : ℤ) ≤ ∑ Q ∈ Kcf, ((eFn Q : ℤ) - k) * ((eFn Q : ℤ) - (k + 1)) := by
    refine Finset.sum_nonneg fun Q _ ↦ ?_
    rcases le_or_gt (eFn Q) k with hle | hgt
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hexpand : ∑ Q ∈ Kcf, ((eFn Q : ℤ) - k) * ((eFn Q : ℤ) - (k + 1)) =
      (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) - (2 * (k : ℤ) + 1) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) +
        (k : ℤ) * (k + 1) * (Kcf.card : ℤ) := by
    have hterm : ∀ Q ∈ Kcf, ((eFn Q : ℤ) - k) * ((eFn Q : ℤ) - (k + 1)) =
        (eFn Q : ℤ) ^ 2 - (2 * (k : ℤ) + 1) * (eFn Q : ℤ) + (k : ℤ) * (k + 1) := fun Q _ ↦ by
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexpand] at hvar
  have hvar_m2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 *
      ((∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) - (2 * (k : ℤ) + 1) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) +
        (k : ℤ) * (k + 1) * (Kcf.card : ℤ)) := mul_nonneg (sq_nonneg _) hvar
  have hS₁z : (∑ Q ∈ Kcf, (eFn Q : ℤ)) = (b₀ : ℤ) * (q + 1) := by exact_mod_cast hS₁
  have hS₂z : (m : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) =
      (q : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) := by exact_mod_cast hS₂
  have hKcfz : (Kcf.card : ℤ) = (q : ℤ) ^ 2 + q + 1 - ((s : ℤ) + 1) * (q + 1) := by
    zify at hKcf; linarith
  have hb₀z : (m : ℤ) * (b₀ : ℤ) = (q : ℤ) * (q - s - 1) := by
    zify at hb₀_eq; change ((s + 2 : ℕ) : ℤ) * b₀ + q * (s + 1) = q ^ 2 at hb₀_eq
    have : (m : ℤ) = s + 2 := by simp [m]
    linarith
  let a : ℤ := (k : ℤ) - 1
  let r₀ : ℤ := (r : ℤ) - 1
  let d₀ : ℤ := (m : ℤ) - r - 1
  have ha : 0 ≤ a := by omega
  have hr₀ : 0 ≤ r₀ := by omega
  have hd₀ : 0 ≤ d₀ := by omega
  have hs_sum : r₀ + d₀ = s := by
    have : (m : ℤ) = s + 2 := by simp [m]
    omega
  have hS₂' : (m : ℤ) ^ 2 * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) =
      (q : ℤ) ^ 2 * (q - s - 1) * (q + 1) := by
    calc (m : ℤ) ^ 2 * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2)
        = (m : ℤ) * ((m : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2)) := by ring
      _ = (m : ℤ) * ((q : ℤ) * ((b₀ : ℤ) * (q + 1))) := by rw [hS₂z, hS₁z]
      _ = (q : ℤ) * ((m : ℤ) * (b₀ : ℤ)) * (q + 1) := by ring
      _ = (q : ℤ) ^ 2 * (q - s - 1) * (q + 1) := by rw [hb₀z]; ring
  have hS₁' : (m : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) = (q : ℤ) * (q - s - 1) * (q + 1) := by
    calc (m : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) = ((m : ℤ) * (b₀ : ℤ)) * (q + 1) := by
          rw [hS₁z]; ring
      _ = (q : ℤ) * (q - s - 1) * (q + 1) := by rw [hb₀z]
  have hm_eq : (m : ℤ) = r₀ + d₀ + 2 := by omega
  have hs_eq : (s : ℤ) = r₀ + d₀ := hs_sum.symm
  have hk_eq : (k : ℤ) = a + 1 := by omega
  have hq_eq : (q : ℤ) = (r₀ + d₀ + 2) * (a + 1) + (r₀ + 1) := by
    have hqr_z : (m : ℤ) * k + r = q := by exact_mod_cast hqr
    rw [hm_eq, hk_eq] at hqr_z
    omega
  have hpoly : (m : ℤ) ^ 2 * ((∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) -
      (2 * (k : ℤ) + 1) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) + (k : ℤ) * (k + 1) * (Kcf.card : ℤ)) =
      -(2 * d₀ + 8 * r₀ + 15 * r₀ * d₀ + 3 * r₀ * d₀ ^ 2 + 8 * r₀ ^ 2 + 11 * r₀ ^ 2 * d₀ +
        r₀ ^ 2 * d₀ ^ 2 + 2 * r₀ ^ 3 + 2 * r₀ ^ 3 * d₀ + 8 * a * d₀ + 6 * a * d₀ ^ 2 +
        a * d₀ ^ 3 + 12 * a * r₀ + 30 * a * r₀ * d₀ + 13 * a * r₀ * d₀ ^ 2 +
        a * r₀ * d₀ ^ 3 + 12 * a * r₀ ^ 2 + 19 * a * r₀ ^ 2 * d₀ + 4 * a * r₀ ^ 2 * d₀ ^ 2 +
        3 * a * r₀ ^ 3 + 3 * a * r₀ ^ 3 * d₀ + 4 * a ^ 2 * d₀ + 4 * a ^ 2 * d₀ ^ 2 +
        a ^ 2 * d₀ ^ 3 + 4 * a ^ 2 * r₀ + 12 * a ^ 2 * r₀ * d₀ + 7 * a ^ 2 * r₀ * d₀ ^ 2 +
        a ^ 2 * r₀ * d₀ ^ 3 + 4 * a ^ 2 * r₀ ^ 2 + 7 * a ^ 2 * r₀ ^ 2 * d₀ +
        2 * a ^ 2 * r₀ ^ 2 * d₀ ^ 2 + a ^ 2 * r₀ ^ 3 + a ^ 2 * r₀ ^ 3 * d₀) := by
    calc (m : ℤ) ^ 2 * ((∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) -
          (2 * (k : ℤ) + 1) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) + (k : ℤ) * (k + 1) * (Kcf.card : ℤ))
        = (m : ℤ) ^ 2 * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) -
            (2 * (k : ℤ) + 1) * (m : ℤ) * ((m : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ))) +
            (k : ℤ) * (k + 1) * (m : ℤ) ^ 2 * (Kcf.card : ℤ) := by ring
      _ = (q : ℤ) ^ 2 * (q - s - 1) * (q + 1) -
            (2 * (k : ℤ) + 1) * (m : ℤ) * ((q : ℤ) * (q - s - 1) * (q + 1)) +
            (k : ℤ) * (k + 1) * (m : ℤ) ^ 2 *
              ((q : ℤ) ^ 2 + q + 1 - ((s : ℤ) + 1) * (q + 1)) := by
            rw [hS₂', hS₁', hKcfz]
      _ = _ := by rw [hm_eq, hs_eq, hk_eq, hq_eq]; ring
  rw [hpoly] at hvar_m2
  have htail : 0 ≤ 15 * r₀ * d₀ + 3 * r₀ * d₀ ^ 2 + 8 * r₀ ^ 2 + 11 * r₀ ^ 2 * d₀ +
      r₀ ^ 2 * d₀ ^ 2 + 2 * r₀ ^ 3 + 2 * r₀ ^ 3 * d₀ + 8 * a * d₀ + 6 * a * d₀ ^ 2 +
      a * d₀ ^ 3 + 12 * a * r₀ + 30 * a * r₀ * d₀ + 13 * a * r₀ * d₀ ^ 2 +
      a * r₀ * d₀ ^ 3 + 12 * a * r₀ ^ 2 + 19 * a * r₀ ^ 2 * d₀ + 4 * a * r₀ ^ 2 * d₀ ^ 2 +
      3 * a * r₀ ^ 3 + 3 * a * r₀ ^ 3 * d₀ + 4 * a ^ 2 * d₀ + 4 * a ^ 2 * d₀ ^ 2 +
      a ^ 2 * d₀ ^ 3 + 4 * a ^ 2 * r₀ + 12 * a ^ 2 * r₀ * d₀ + 7 * a ^ 2 * r₀ * d₀ ^ 2 +
      a ^ 2 * r₀ * d₀ ^ 3 + 4 * a ^ 2 * r₀ ^ 2 + 7 * a ^ 2 * r₀ ^ 2 * d₀ +
      2 * a ^ 2 * r₀ ^ 2 * d₀ ^ 2 + a ^ 2 * r₀ ^ 3 + a ^ 2 * r₀ ^ 3 * d₀ := by positivity
  linarith

/-- **Barlotti's unique extension theorem (1956)**: if `K` is an `((s + 1) * (q + 1), s + 2)`-arc
in `ℙ F (Fin 3 → F)` and `(s + 2) ∣ q`, then there exists a unique point `X ∉ K` avoiding all
secants (and lying on all `q + 1` tangents) of `K`; moreover, `insert X K` is the unique maximal
`((s + 1) * (q + 1) + 1, s + 2)`-arc extending `K`. -/
theorem exists_unique_extension_of_isProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hdvd : (s + 2) ∣ Nat.card F)
    (hK : IsProjectiveArc K ((s + 1) * (Nat.card F + 1)) (s + 2)) :
    ∃! X : ℙ F (Fin 3 → F),
      X ∉ K ∧
      (∀ H : Projectivization.Subspace F (Fin 3 → F), IsTangentHyperplane K (s + 2) H → X ∈ H) ∧
      (∀ H : Projectivization.Subspace F (Fin 3 → F), IsSecantHyperplane K (s + 2) H → X ∉ H) ∧
      IsMaximalProjectiveArc F (insert X K) s ∧
      (∀ Y : ℙ F (Fin 3 → F), Y ∉ K → IsMaximalProjectiveArc F (insert Y K) s → Y = X) := by
  classical
  have hK_iff := isProjectiveArc_iff.mp hK
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
  have : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace F 3
  let _ : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
  let Kcf := Finset.univ.filter fun Q : ℙ F (Fin 3 → F) ↦ Q ∉ K
  obtain ⟨_, _, hS₂⟩ := external_moment_identities_fin_three hK Kcf (fun Q ↦ by simp [Kcf])
  let xFn : ℙ F (Fin 3 → F) → ℕ := fun Q ↦
    {H : Projectivization.Subspace F (Fin 3 → F) | IsSecantHyperplane K (s + 2) H ∧ Q ∈ H}.ncard
  let yFn : ℙ F (Fin 3 → F) → ℕ := fun Q ↦
    {H : Projectivization.Subspace F (Fin 3 → F) | IsTangentHyperplane K (s + 2) H ∧ Q ∈ H}.ncard
  let eFn : ℙ F (Fin 3 → F) → ℕ := fun Q ↦
    {H : Projectivization.Subspace F (Fin 3 → F) | IsExternalHyperplane K H ∧ Q ∈ H}.ncard
  have hy_pos : ∀ Q ∉ K, 1 ≤ yFn Q := fun Q hQK ↦ by
    obtain ⟨_, _, hye⟩ := offArc_line_counts_of_isProjectiveArc_fin_three hK hQK
    change yFn Q + (s + 2) * eFn Q = Nat.card F + 1 at hye
    by_contra h0
    have hy0 : yFn Q = 0 := by omega
    rw [hy0, zero_add] at hye
    have hdvd1 : (s + 2) ∣ Nat.card F + 1 := ⟨eFn Q, hye.symm⟩
    have h1 := (Nat.dvd_add_right hdvd).mp hdvd1
    have := Nat.le_of_dvd zero_lt_one h1
    omega
  have hsum_zero : ∑ Q ∈ Kcf, eFn Q * (yFn Q - 1) = 0 := by
    have hterm : ∀ Q ∈ Kcf, ((eFn Q * (yFn Q - 1) : ℕ) : ℤ) =
        (Nat.card F : ℤ) * eFn Q - (s + 2 : ℤ) * eFn Q ^ 2 := fun Q hQ ↦ by
      have hQK : Q ∉ K := (Finset.mem_filter.mp hQ).2
      obtain ⟨_, _, hye⟩ := offArc_line_counts_of_isProjectiveArc_fin_three hK hQK
      have hy1 := hy_pos Q hQK
      have hye_z : (yFn Q : ℤ) + (s + 2 : ℤ) * eFn Q = Nat.card F + 1 := by exact_mod_cast hye
      rw [Nat.cast_mul, Nat.cast_sub hy1, Nat.cast_one]
      have hsub : (yFn Q : ℤ) - 1 = Nat.card F - (s + 2 : ℤ) * eFn Q := by linarith [hye_z]
      rw [hsub]; ring
    have hsum_z : (∑ Q ∈ Kcf, ((eFn Q * (yFn Q - 1) : ℕ) : ℤ)) = 0 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS₂z : (s + 2 : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ) ^ 2) =
          (Nat.card F : ℤ) * (∑ Q ∈ Kcf, (eFn Q : ℤ)) := by exact_mod_cast hS₂
      linarith [hS₂z]
    rw [← Nat.cast_sum] at hsum_z
    exact Int.ofNat.inj hsum_z
  have he_or_y : ∀ Q ∉ K, eFn Q = 0 ∨ yFn Q = 1 := fun Q hQK ↦ by
    have hmem : Q ∈ Kcf := Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQK⟩
    have hprod : eFn Q * (yFn Q - 1) = 0 :=
      Finset.sum_eq_zero_iff.mp hsum_zero Q hmem
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl h0
    · right; have := hy_pos Q hQK; omega
  have hT_card := ncard_tangents_of_isProjectiveArc_fin_three hK
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  obtain ⟨Tf_sub, hTf_sub, hTf_card⟩ := Set.exists_subset_card_eq
    (s := {H : Projectivization.Subspace F (Fin 3 → F) | IsTangentHyperplane K (s + 2) H})
    (by rw [hT_card]; omega : 2 ≤ _)
  let Tf2 := (Set.toFinite Tf_sub).toFinset
  have hTf2_card : Tf2.card = 2 := by
    rw [← Set.ncard_coe_finset, (Set.toFinite Tf_sub).coe_toFinset]; exact hTf_card
  obtain ⟨H₁, H₂, hH₁₂, hTf2⟩ := Finset.card_eq_two.mp hTf2_card
  have hH₁T : IsTangentHyperplane K (s + 2) H₁ :=
    hTf_sub ((Set.toFinite Tf_sub).mem_toFinset.mp (show H₁ ∈ Tf2 by rw [hTf2]; simp))
  have hH₂T : IsTangentHyperplane K (s + 2) H₂ :=
    hTf_sub ((Set.toFinite Tf_sub).mem_toFinset.mp (show H₂ ∈ Tf2 by rw [hTf2]; simp))
  have hH₁T' := isTangentHyperplane_iff.mp hH₁T
  have hH₂T' := isTangentHyperplane_iff.mp hH₂T
  obtain ⟨X, ⟨hXH₁, hXH₂⟩, _⟩ :=
    exists_unique_inter_of_isProjectiveHyperplane_ne_fin_three hH₁T'.1 hH₂T'.1 hH₁₂
  have hXK : X ∉ K := fun hXK ↦ by
    obtain ⟨H₀, ⟨_, -, -, -, hsec₀⟩, _⟩ :=
      exists_unique_tangent_through_point_fin_three hK hXK
    have hsec1 : H₁ = H₀ := by
      by_contra hne
      have hs := isSecantHyperplane_iff.mp (hsec₀ H₁ hH₁T'.1 hXH₁ hne)
      have := hH₁T'.2.2; omega
    have hsec2 : H₂ = H₀ := by
      by_contra hne
      have hs := isSecantHyperplane_iff.mp (hsec₀ H₂ hH₂T'.1 hXH₂ hne)
      have := hH₂T'.2.2; omega
    exact hH₁₂ (hsec1.trans hsec2.symm)
  have hyX_ge2 : 2 ≤ yFn X := by
    let TfX := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 3 → F) ↦
      IsTangentHyperplane K (s + 2) H ∧ X ∈ H
    have hsub : ({H₁, H₂} : Finset _) ⊆ TfX := by
      intro H hH
      simp only [Finset.mem_insert, Finset.mem_singleton] at hH
      rcases hH with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₁T, hXH₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH₂T, hXH₂⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hH₁₂, card_filter_eq_ncard] at hcard
    exact hcard
  have heX0 : eFn X = 0 := (he_or_y X hXK).resolve_right (by omega)
  obtain ⟨htotX, hxX_eq, hyeX⟩ := offArc_line_counts_of_isProjectiveArc_fin_three hK hXK
  change xFn X + yFn X + eFn X = Nat.card F + 1 at htotX
  change xFn X = (s + 1) * eFn X at hxX_eq
  change yFn X + (s + 2) * eFn X = Nat.card F + 1 at hyeX
  have hxX0 : xFn X = 0 := by rw [hxX_eq, heX0, mul_zero]
  have hyX_all : yFn X = Nat.card F + 1 := by omega
  have h_all_tan_mem : ∀ Z : ℙ F (Fin 3 → F), yFn Z = Nat.card F + 1 →
      ∀ H : Projectivization.Subspace F (Fin 3 → F), IsTangentHyperplane K (s + 2) H → Z ∈ H := by
    intro Z hyZ H hHT
    by_contra hZH
    let TfZ := Finset.univ.filter fun H' : Projectivization.Subspace F (Fin 3 → F) ↦
      IsTangentHyperplane K (s + 2) H' ∧ Z ∈ H'
    let Tf := Finset.univ.filter (IsTangentHyperplane K (s + 2))
    have hsub : insert H TfZ ⊆ Tf := by
      intro H' hH'
      rcases Finset.mem_insert.mp hH' with rfl | hH'Z
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHT⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hH'Z).2.1⟩
    have hnot : H ∉ TfZ := fun hm ↦ hZH (Finset.mem_filter.mp hm).2.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, card_filter_eq_ncard,
      card_filter_eq_ncard (IsTangentHyperplane K (s + 2)), hT_card] at hcard
    change yFn Z + 1 ≤ Nat.card F + 1 at hcard
    omega
  have hX_tan := h_all_tan_mem X hyX_all
  have hX_sec : ∀ H : Projectivization.Subspace F (Fin 3 → F), IsSecantHyperplane K (s + 2) H →
    X ∉ H := by
    intro H hHS hXH
    let SfX := Finset.univ.filter fun H' : Projectivization.Subspace F (Fin 3 → F) ↦
      IsSecantHyperplane K (s + 2) H' ∧ X ∈ H'
    have hmem : H ∈ SfX := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHS, hXH⟩
    have hpos : 0 < SfX.card := Finset.card_pos.mpr ⟨H, hmem⟩
    rw [card_filter_eq_ncard] at hpos
    change 0 < xFn X at hpos
    omega
  have hX_ext : IsMaximalProjectiveArc F (insert X K) s := by
    rw [isMaximalProjectiveArc_iff, show (s + 1) * (Nat.card F + 1) + 3 - 2 =
      (s + 1) * (Nat.card F + 1) + 1 by omega, show 3 + s - 1 = s + 2 by omega]
    exact isProjectiveArc_insert_of_notMem_secant hK hXK hX_sec
  have hY_uniq : ∀ Y : ℙ F (Fin 3 → F),
      Y ∉ K → (∀ H : Projectivization.Subspace F (Fin 3 → F), IsSecantHyperplane K (s + 2) H →
        Y ∉ H) →
      Y = X := by
    intro Y hYK hYsec
    by_contra hYX
    let SfY := Finset.univ.filter fun H : Projectivization.Subspace F (Fin 3 → F) ↦
      IsSecantHyperplane K (s + 2) H ∧ Y ∈ H
    have hSfY0 : xFn Y = 0 := by
      have hbot : SfY = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun H _ ⟨hHS, hYH⟩ ↦ hYsec H hHS hYH
      have hc : SfY.card = 0 := by rw [hbot, Finset.card_empty]
      rwa [card_filter_eq_ncard] at hc
    obtain ⟨htotY, hxY_eq, hyeY⟩ := offArc_line_counts_of_isProjectiveArc_fin_three hK hYK
    change xFn Y + yFn Y + eFn Y = Nat.card F + 1 at htotY
    change xFn Y = (s + 1) * eFn Y at hxY_eq
    change yFn Y + (s + 2) * eFn Y = Nat.card F + 1 at hyeY
    have heY0 : eFn Y = 0 := by
      have : (s + 1) * eFn Y = 0 := by rw [← hxY_eq, hSfY0]
      exact (mul_eq_zero.mp this).resolve_left (by omega)
    have hyY_all : yFn Y = Nat.card F + 1 := by omega
    have hY_tan := h_all_tan_mem Y hyY_all
    have h1 := eq_joinLine_of_isProjectiveHyperplane_fin_three hYX hH₁T'.1 (hY_tan H₁ hH₁T) hXH₁
    have h2 := eq_joinLine_of_isProjectiveHyperplane_fin_three hYX hH₂T'.1 (hY_tan H₂ hH₂T) hXH₂
    exact hH₁₂ (h1.trans h2.symm)
  have hY_ext_uniq : ∀ Y : ℙ F (Fin 3 → F), Y ∉ K → IsMaximalProjectiveArc F (insert Y K) s →
      Y = X := fun Y hYK hYmax ↦ by
    apply hY_uniq Y hYK
    intro H hHS hYH
    have hHS' := isSecantHyperplane_iff.mp hHS
    have hYm := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hYmax)
    have hle := hYm.2.2.2.1 H hHS'.1
    rw [Set.insert_inter_of_mem hYH,
      Set.ncard_insert_of_notMem (fun h : Y ∈ K ∩ (H : Set _) ↦ hYK h.1) (Set.toFinite _),
      hHS'.2] at hle
    omega
  refine ⟨X, ⟨hXK, hX_tan, hX_sec, hX_ext, hY_ext_uniq⟩, ?_⟩
  rintro Y ⟨hYK, -, hYsec, -, -⟩
  exact hY_uniq Y hYK hYsec

/-- Every line `H` of `ℙ F (Fin 3 → F)` meets a maximal arc `K` of parameter `s` in either `0` or
`s + 2` points (`two-intersection property`). -/
theorem ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hK : IsMaximalProjectiveArc F K s)
    {H : Projectivization.Subspace F (Fin 3 → F)} (hH : IsProjectiveHyperplane H) :
    (K ∩ H).ncard = 0 ∨ (K ∩ H).ncard = s + 2 := by
  classical
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  by_cases h0 : (K ∩ H).ncard = 0
  · exact Or.inl h0
  · right
    have hne : (K ∩ (H : Set (ℙ F (Fin 3 → F)))).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact h0 (by simp [hempty])
    obtain ⟨P, hPK, hPH⟩ := hne
    have : Finite (Fin 3 → F) := Module.finite_of_finite F
    let _ : Fintype (ℙ F (Fin 3 → F)) := Fintype.ofFinite _
    have : Finite (Projectivization.Subspace F (Fin 3 → F)) := finite_subspace F 3
    let _ : Fintype (Projectivization.Subspace F (Fin 3 → F)) := Fintype.ofFinite _
    let Kf := (Set.toFinite K).toFinset
    let Kpf := Kf.erase P
    have hP_Kf : P ∈ Kf := (Set.toFinite K).mem_toFinset.mpr hPK
    have hKpf_card : Kpf.card = (s + 1) * (Nat.card F + 1) := by
      rw [Finset.card_erase_of_mem hP_Kf, ← Set.ncard_coe_finset, (Set.toFinite K).coe_toFinset,
        hK_iff.2.2.1]
      omega
    let hypsP := Finset.univ.filter fun L : Projectivization.Subspace F (Fin 3 → F) ↦
      IsProjectiveHyperplane L ∧ P ∈ L
    have hhypsP_card : hypsP.card = Nat.card F + 1 := by
      rw [card_filter_eq_ncard, ncard_hyperplanes_through_fin_three P]
    have hsum : ∑ L ∈ hypsP, ((K ∩ (L : Set _)).ncard - 1) = (s + 1) * (Nat.card F + 1) := by
      have hterm : ∀ L ∈ hypsP, (K ∩ (L : Set _)).ncard - 1 =
          ∑ Q ∈ Kpf, if Q ∈ L then 1 else 0 := fun L hL ↦ by
        have hPL : P ∈ L := (Finset.mem_filter.mp hL).2.2
        let AL := Kf.filter fun Q ↦ Q ∈ L
        have hAL_card : AL.card = (K ∩ (L : Set _)).ncard := by
          rw [← Set.ncard_coe_finset]; congr 1; ext Q; simp [AL, Kf]
        have hPAL : P ∈ AL := Finset.mem_filter.mpr ⟨hP_Kf, hPL⟩
        rw [← hAL_card, ← Finset.card_erase_of_mem hPAL, ← Finset.card_filter]
        congr 1; ext Q; simp [AL, Kpf, Finset.mem_erase, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      have hinner : ∀ Q ∈ Kpf, (∑ L ∈ hypsP, if Q ∈ L then 1 else 0) = 1 := fun Q hQ ↦ by
        have hQP : Q ≠ P := (Finset.mem_erase.mp hQ).1
        rw [← Finset.card_filter]
        have hset : ((hypsP.filter fun L ↦ Q ∈ L : Finset _) : Set _) = {joinLine Q P} := by
          ext L
          simp only [Finset.coe_filter, hypsP, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨hL, h2⟩, h1⟩ ↦ eq_joinLine_of_isProjectiveHyperplane_fin_three hQP hL h1 h2,
            fun h ↦ h ▸ ⟨⟨isProjectiveHyperplane_joinLine_fin_three hQP, mem_joinLine_right _ _⟩,
              mem_joinLine_left _ _⟩⟩
        rw [← Set.ncard_coe_finset, hset, Set.ncard_singleton]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one, hKpf_card]
    have hle : ∀ L ∈ hypsP, (K ∩ (L : Set _)).ncard - 1 ≤ s + 1 := fun L hL ↦ by
      have hle_r := hK_iff.2.2.2.1 L (Finset.mem_filter.mp hL).2.1
      omega
    have hH_mem : H ∈ hypsP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH, hPH⟩
    have hgap : ∑ L ∈ hypsP, (s + 1 - ((K ∩ (L : Set _)).ncard - 1)) = 0 := by
      have h1 : ∑ L ∈ hypsP, ((s + 1 - ((K ∩ (L : Set _)).ncard - 1)) +
          ((K ∩ (L : Set _)).ncard - 1)) = ∑ _L ∈ hypsP, (s + 1) :=
        Finset.sum_congr rfl fun L hL ↦ Nat.sub_add_cancel (hle L hL)
      rw [Finset.sum_add_distrib, Finset.sum_const, hhypsP_card, smul_eq_mul, hsum,
        mul_comm] at h1
      omega
    have hH_zero : s + 1 - ((K ∩ (H : Set _)).ncard - 1) = 0 :=
      Finset.sum_eq_zero_iff.mp hgap H hH_mem
    have hH_le := hle H hH_mem
    have hH_pos : 1 ≤ (K ∩ (H : Set _)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨P, hPK, hPH⟩
    omega

/-- Deleting any point `P ∈ K` from a maximal arc `K` of parameter `s` in `ℙ F (Fin 3 → F)` yields
an `((s + 1) * (q + 1), s + 2)`-arc `K \ {P}`. -/
theorem isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three {s : ℕ}
    {K : Set (ℙ F (Fin 3 → F))} (hK : IsMaximalProjectiveArc F K s)
    {P : ℙ F (Fin 3 → F)} (hPK : P ∈ K) :
    IsProjectiveArc (K \ {P}) ((s + 1) * (Nat.card F + 1)) (s + 2) := by
  have : Finite (Fin 3 → F) := Module.finite_of_finite F
  have hK_iff := isProjectiveArc_iff.mp (isMaximalProjectiveArc_iff.mp hK)
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hK_card : K.ncard = (s + 1) * (Nat.card F + 1) + 1 := by
    have := hK_iff.2.2.1; omega
  have hs_diff : (K \ {P}).ncard = (s + 1) * (Nat.card F + 1) := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hPK) (Set.toFinite _), hK_card,
      Set.ncard_singleton, Nat.add_sub_cancel]
  have hdiff_pos : 0 < (K \ {P}).ncard := by rw [hs_diff]; positivity
  obtain ⟨Q, hQK, hQP⟩ := (Set.ncard_pos (Set.toFinite (K \ {P}))).mp hdiff_pos
  have hne : P ≠ Q := Ne.symm (Set.mem_singleton_iff.not.mp hQP)
  have hL_card :
      {L : Projectivization.Subspace F (Fin 3 →
        F) | IsProjectiveHyperplane L ∧ Q ∈ L}.ncard = Nat.card F + 1 :=
    ncard_hyperplanes_through_fin_three Q
  have hsub_ne :
      {L : Projectivization.Subspace F (Fin 3 →
        F) | IsProjectiveHyperplane L ∧ Q ∈ L} ≠ {joinLine P Q} := by
    intro heq
    have hcard := congrArg Set.ncard heq
    rw [hL_card, Set.ncard_singleton] at hcard
    omega
  have hex_L :
      ∃ L : Projectivization.Subspace F (Fin 3 →
        F), IsProjectiveHyperplane L ∧ Q ∈ L ∧ L ≠ joinLine P Q := by
    by_contra hnone
    push Not at hnone
    apply hsub_ne
    refine Set.eq_of_subset_of_ncard_le (fun L hL ↦ Set.mem_singleton_iff.mpr (hnone L hL.1 hL.2))
      ?_ (Set.finite_singleton _)
    rw [Set.ncard_singleton, hL_card]; omega
  obtain ⟨L, hL, hQL, hLne⟩ := hex_L
  have hPL : P ∉ L :=
    fun hPL ↦ hLne (eq_joinLine_of_isProjectiveHyperplane_fin_three hne hL hPL hQL)
  have hKL_pos : 0 < (K ∩ (L : Set _)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨Q, hQK, hQL⟩
  have hKL_sec : (K ∩ (L : Set _)).ncard = s + 2 :=
    (ncard_inter_mem_zero_or_secant_of_isMaximalProjectiveArc_fin_three hK hL).resolve_left
      (by omega)
  have hdiff_inter : (K \ {P}) ∩ (L : Set _) = K ∩ (L : Set _) := by
    ext R
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun heq ↦ hPL (heq ▸ h2)⟩, h2⟩⟩
  rw [isProjectiveArc_iff]
  refine ⟨by rw [Module.finrank_fin_fun]; omega, ?_, hs_diff, ?_,
    ⟨L, hL, by rw [hdiff_inter, hKL_sec]⟩⟩
  · have h3 : 3 ≤ Nat.card F + 1 := by omega
    zify [show 1 ≤ (s + 1) * (Nat.card F + 1) by nlinarith]
    nlinarith [h3]
  · intro H hH
    have hle := hK_iff.2.2.2.1 H hH
    rw [show 3 + s - 1 = s + 2 by omega] at hle
    exact (Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
      (Set.toFinite _)).trans hle

/-- If `0 < s < q - 2` and `¬ (s + 2) ∣ q`, then
`maxProjectiveArcSize F 3 s ≤ (s + 1) * (q + 1) - 1`. -/
theorem maxProjectiveArcSize_le_of_not_dvd {s : ℕ}
    (hs_pos : 0 < s) (hs_lt : s < Nat.card F - 2) (hndvd : ¬ (s + 2) ∣ Nat.card F) :
    maxProjectiveArcSize F 3 s ≤ (s + 1) * (Nat.card F + 1) - 1 := by
  have hub := maxProjectiveArcSize_le F (k := 3) (by omega) s
  rw [show (s + 1) * (Nat.card F + 1) + 3 - 2 = (s + 1) * (Nat.card F + 1) + 1 by omega] at hub
  by_contra hlt
  have hge : (s + 1) * (Nat.card F + 1) ≤ maxProjectiveArcSize F 3 s := by omega
  obtain ⟨K, hK, _⟩ :=
    exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize (F := F) (k := 3) (s := s)
      (by omega) (by positivity) hge
  have hK_size : maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) ∨
      maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1 := by omega
  rcases hK_size with heq | heq
  · rw [heq, show 3 + s - 1 = s + 2 by omega] at hK
    exact hndvd (dvd_of_isProjectiveArc_fin_three hs_pos hs_lt hK)
  · have hmax : IsMaximalProjectiveArc F K s := by
      rw [isMaximalProjectiveArc_iff, show (s + 1) * (Nat.card F + 1) + 3 - 2 =
        (s + 1) * (Nat.card F + 1) + 1 by omega, ← heq]
      exact hK
    have : Finite (Fin 3 → F) := Module.finite_of_finite F
    have hK_iff := isProjectiveArc_iff.mp hK
    have hKpos : 0 < K.ncard := by rw [hK_iff.2.2.1, heq]; positivity
    obtain ⟨P, hPK⟩ := (Set.ncard_pos (Set.toFinite K)).mp hKpos
    exact hndvd (dvd_of_isProjectiveArc_fin_three hs_pos hs_lt
      (isProjectiveArc_sdiff_singleton_of_isMaximalProjectiveArc_fin_three hmax hPK))

/-- If `(s + 2) ∣ q` and `(s + 1) * (q + 1) ≤ maxProjectiveArcSize F 3 s`, then
`maxProjectiveArcSize F 3 s = (s + 1) * (q + 1) + 1`. -/
theorem maxProjectiveArcSize_eq_of_dvd_of_le {s : ℕ}
    (hdvd : (s + 2) ∣ Nat.card F)
    (hle : (s + 1) * (Nat.card F + 1) ≤ maxProjectiveArcSize F 3 s) :
    maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) + 1 := by
  have hub := maxProjectiveArcSize_le F (k := 3) (by omega) s
  rw [show (s + 1) * (Nat.card F + 1) + 3 - 2 = (s + 1) * (Nat.card F + 1) + 1 by omega] at hub
  by_contra hne
  have heq : maxProjectiveArcSize F 3 s = (s + 1) * (Nat.card F + 1) := by omega
  obtain ⟨K, hK, hcomp⟩ :=
    exists_complete_isProjectiveArc_of_le_maxProjectiveArcSize (F := F) (k := 3) (s := s)
      (by omega) (by positivity) hle
  rw [heq] at hK
  rw [show 3 + s - 1 = s + 2 by omega] at hK hcomp
  have hK_iff := isProjectiveArc_iff.mp hK
  obtain ⟨X, ⟨hXK, -, -, hmax, -⟩, _⟩ :=
    exists_unique_extension_of_isProjectiveArc_fin_three hdvd hK
  rw [isMaximalProjectiveArc_iff, show (s + 1) * (Nat.card F + 1) + 3 - 2 =
    (s + 1) * (Nat.card F + 1) + 1 by omega, show 3 + s - 1 = s + 2 by omega] at hmax
  exact (isCompleteProjectiveArc_iff.mp hcomp) X hXK (by rwa [hK_iff.2.2.1])

end BarlottiPlanar

end PaperLib.Projectivization
