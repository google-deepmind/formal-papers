module

public import PaperLib.NumberTheory.Divisor.NumericalSemigroup.KunzCoordinate

import PaperLib.NumberTheory.Divisor.NumericalSemigroup.KunzChainBound
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential Tail Bound for Numerical Semigroups Above Three Multiplicities

This module defines `PaperLib.AddSubmonoid.deepSemigroupsOfGenus g`, the set of numerical semigroups
`S` of genus `g` whose conductor satisfies `3 m(S) < c(S)`, and proves Zhai's exponential tail
estimate `|deepSemigroupsOfGenus g| ≤ 306 (g + 1)^3 (323 / 200)^g`, establishing
`|deepSemigroupsOfGenus g| / φ^g → 0` as `g → ∞`.

In the remaining intermediate regime `3 m(S) < c(S) ≤ 5 m(S)` (`D = (c(S) - 1) / m(S) ∈ {3, 4}`),
we split according to whether every nonzero residue has positive Kunz coordinate (`∀ r ∈ [1, m),
1 ≤ kunzCoord S r`, bounded directly at `z = 5 / 8`) or whether there exists a minimal residue
`a₁ ∈ [1, m)` with `kunzCoord S a₁ = 0`, where Kunz subadditivity induces stride-`a₁` transitions
across reflection pairs controlled by `KunzChainBound`.

## Main definitions

- `PaperLib.AddSubmonoid.deepSemigroupsOfGenus`: numerical semigroups `S` of genus `g` satisfying
  `3 m(S) < c(S)`.

## Main results

- `PaperLib.AddSubmonoid.closure_two_odd_mem_deepSemigroupsOfGenus`: for every `g ≥ 4`,
  `⟨2, 2g + 1⟩ ∈ deepSemigroupsOfGenus g`.
- `PaperLib.AddSubmonoid.ncard_conductor_three_four_multiplicity_le`: for every `g : ℕ`,
  `|{S ∈ 𝒮_g | 3 m(S) < c(S) ≤ 5 m(S)}| ≤ 300 (g + 1)^3 (323 / 200)^g`.
- `PaperLib.AddSubmonoid.ncard_deepSemigroupsOfGenus_le`,
  `PaperLib.AddSubmonoid.tendsto_ncard_deepSemigroupsOfGenus_div_goldenRatio_pow`:
  exponential bound `306 (g + 1)^3 (323 / 200)^g` on `deepSemigroupsOfGenus g` and `o(φ^g)` decay.

## References

- E. Kunz, *Über die Klassifikation numerischer Halbgruppen*, Regensburger Mathematische Schriften
  **11**, Universität Regensburg, 1987.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

/-- The set of numerical semigroups `S` of genus `g` with conductor strictly exceeding three
multiplicities (`3 m(S) < c(S)`), corresponding to Kunz depth at least `4`. -/
def deepSemigroupsOfGenus (g : ℕ) : Set (AddSubmonoid ℕ) :=
  {S ∈ numericalSemigroupsOfGenus g | 3 * S.numericalMultiplicity < S.numericalConductor}

/-- Membership criterion for `PaperLib.AddSubmonoid.deepSemigroupsOfGenus`. -/
theorem mem_deepSemigroupsOfGenus_iff {g : ℕ} {S : AddSubmonoid ℕ} :
    S ∈ deepSemigroupsOfGenus g ↔
      S ∈ numericalSemigroupsOfGenus g ∧ 3 * S.numericalMultiplicity < S.numericalConductor :=
  Iff.rfl

/-- For every `g ≥ 4`, the two-generator semigroup `⟨2, 2g + 1⟩` lies in
`deepSemigroupsOfGenus g`. -/
theorem closure_two_odd_mem_deepSemigroupsOfGenus {g : ℕ} (hg : 4 ≤ g) :
    AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ) ∈ deepSemigroupsOfGenus g := by
  set S := AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_two_odd g
  have h2 : 2 ∈ S := mem_closure_two_odd.mpr (Or.inl ⟨1, by ring⟩)
  have hm_le : S.numericalMultiplicity ≤ 2 := numericalMultiplicity_le h2 (by omega)
  refine ⟨⟨hS, numericalGenus_closure_two_odd g⟩, ?_⟩
  rw [numericalConductor_closure_two_odd g]
  omega

private theorem sum_range_reflection_split_deep :
    ∀ (N : ℕ) (h : ℕ → ℕ),
      ∑ j ∈ Finset.range N, h j =
        (if N % 2 = 1 then h (N / 2) else 0) +
          ∑ k ∈ Finset.range (N / 2), (h k + h (N - 1 - k))
  | 0, _ => by simp
  | 1, h => by simp
  | N + 2, h => by
    have hpeel : ∑ j ∈ Finset.range (N + 2), h j =
        h 0 + (∑ j ∈ Finset.range N, h (j + 1)) + h (N + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' h N]
      ring
    rw [hpeel, sum_range_reflection_split_deep N (fun j ↦ h (j + 1))]
    have hdiv : (N + 2) / 2 = N / 2 + 1 := Nat.add_div_right N (by omega)
    have hmod : (N + 2) % 2 = N % 2 := Nat.add_mod_right N 2
    rw [hdiv, hmod, Finset.sum_range_succ' (fun k ↦ h k + h (N + 2 - 1 - k)) (N / 2)]
    have hsum_eq : ∑ k ∈ Finset.range (N / 2), (h (k + 1) + h (N - 1 - k + 1)) =
        ∑ k ∈ Finset.range (N / 2), (h (k + 1) + h (N + 2 - 1 - (k + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      congr 2
      omega
    have h0_eq : h 0 + h (N + 2 - 1 - 0) = h 0 + h (N + 1) := by simp
    rw [hsum_eq, h0_eq]
    ring

private theorem card_fiber_all_pos_kunzCoord_le (g m : ℕ) (hm : 2 ≤ m) :
    ({S ∈ numericalSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 5 * m ∧
      ∀ r ∈ Finset.Ico 1 m, 1 ≤ kunzCoord S r}.ncard : ℝ) ≤
      ((323 : ℝ) / 200) ^ g := by
  classical
  set Sset := {S ∈ numericalSemigroupsOfGenus g |
    S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 5 * m ∧
    ∀ r ∈ Finset.Ico 1 m, 1 ≤ kunzCoord S r}
  have hfin : Sset.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  set z : ℝ := 5 / 8
  have hz_pos : 0 < z := by norm_num [z]
  let Ω := Fintype.piFinset fun _ : Fin (m - 1) ↦ Finset.Icc 1 4
  let ψ : AddSubmonoid ℕ → (Fin (m - 1) → ℕ) := fun S i ↦ kunzCoord S (i.val + 1)
  have hzg : z ^ g * (Sset.ncard : ℝ) ≤
      ∑ f ∈ Ω, ∏ i : Fin (m - 1), z ^ (f i + 1) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum_of_injOn ψ ?_ (Finset.image_subset_iff.mpr ?_) (fun S hS ↦ ?_)
      (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _)
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
      refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁.1.1 hS₂.1.1
        (hS₁.2.1.trans hS₂.2.1.symm) fun r hr ↦ ?_
      rw [hS₁.2.1, Finset.mem_Ico] at hr
      have hv := congr_fun heq ⟨r - 1, by omega⟩
      dsimp only [ψ] at hv
      rwa [Nat.sub_add_cancel hr.1] at hv
    · intro S hSm
      rw [Set.Finite.mem_toFinset] at hSm
      rw [Fintype.mem_piFinset]
      intro i
      have hi := i.isLt
      rw [Finset.mem_Icc]
      refine ⟨hSm.2.2.2 (i.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hSm.1.1 ?_)
      have hm_eq := hSm.2.1
      have hc_le := hSm.2.2.1
      omega
    · rw [Set.Finite.mem_toFinset] at hS
      rw [Finset.prod_pow_eq_pow_sum]
      refine le_of_eq (congr_arg (z ^ ·) ?_)
      have hg_eq := sum_Ico_kunzCoord_add_one_eq_numericalGenus hS.1.1
      rw [hS.2.1, hS.1.2] at hg_eq
      rw [← hg_eq, Finset.sum_Ico_eq_sum_range]
      have hcongr : (∑ x : Fin (m - 1), (ψ S x + 1)) =
          ∑ x : Fin (m - 1), (kunzCoord S (1 + x.val) + 1) :=
        Finset.sum_congr rfl fun x _ ↦ by
          dsimp only [ψ]
          rw [add_comm (x : ℕ) 1]
      rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ kunzCoord S (1 + k) + 1) (m - 1)]
  have hpow_le : ∑ f ∈ Ω, ∏ i : Fin (m - 1), z ^ (f i + 1) ≤ 1 := by
    rw [← Finset.sum_pow' (Finset.Icc 1 4) (fun a : ℕ ↦ z ^ (a + 1)) (m - 1)]
    have hbase : ∑ a ∈ Finset.Icc 1 4, z ^ (a + 1) ≤ 1 := by
      have hicc : Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) := by
        ext a
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hicc]
      norm_num [z]
    exact pow_le_one₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _) hbase
  have hzg1 : z ^ g * (Sset.ncard : ℝ) ≤ 1 := hzg.trans hpow_le
  have hcard_85 : (Sset.ncard : ℝ) ≤ ((8 : ℝ) / 5) ^ g := by
    have hmul := mul_le_mul_of_nonneg_left hzg1 (by positivity : 0 ≤ ((8 : ℝ) / 5) ^ g)
    have hone : ((8 : ℝ) / 5) ^ g * z ^ g = 1 := by
      rw [← mul_pow]
      norm_num [z]
    rw [← mul_assoc, hone, one_mul, mul_one] at hmul
    exact hmul
  exact hcard_85.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) g)

private theorem card_fiber_zero_kunzCoord_with_z_le {g m F a₁ D : ℕ} (hm : 2 ≤ m)
    (hD_eq : F / m = D) (hD_ge : 3 ≤ D) (hD_le : D ≤ 4) (ha₁_pos : 1 ≤ a₁) (ha₁_lt : a₁ < m)
    {z z_inv : ℝ} (hz_pos : 0 < z) (hz_le1 : z ≤ 1) (hz_inv_pos : 0 < z_inv)
    (hzz : z_inv * z = 1)
    (hmid_le : ∑ a ∈ Finset.range (D + 1), z ^ (a + 1) ≤ 3)
    (hchain : z_inv ^ g *
      (∑ fA ∈ kunzPairChainSetA D (F % m) a₁,
        ∏ k : Fin ((F % m - 1) / 2), z ^ (2 + (fA k).1.val + (fA k).2.val)) *
      (∑ fB ∈ kunzPairChainSetB D m (F % m) a₁,
        ∏ k : Fin ((m - 1 - F % m) / 2), z ^ (2 + (fB k).1.val + (fB k).2.val)) ≤
      8 * ((323 : ℝ) / 200) ^ g) :
    ({S ∈ numericalSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
      kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}.ncard : ℝ) ≤
      72 * ((323 : ℝ) / 200) ^ g := by
  classical
  set Sset := {S ∈ numericalSemigroupsOfGenus g |
    S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
    kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}
  have hfin : Sset.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  by_cases hne_set : Sset.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne_set
    have hne_top : S₀ ≠ ⊤ := by
      intro htop
      have h2 := hS₀.2.2.1
      rw [htop, numericalConductor_top] at h2
      omega
    have hF_eq : S₀.numericalConductor - 1 = F := by
      have h2 := hS₀.2.2.1
      omega
    set r₀ := F % m
    have hcstr₀ := frobenius_kunzCoord_constraints hS₀.1.1 hne_top
    dsimp only at hcstr₀
    rw [hS₀.2.1, hF_eq, hD_eq] at hcstr₀
    rcases hcstr₀ with ⟨hr₀_pos, hr₀_lt, _, _, _⟩
    set P₁ := (r₀ - 1) / 2
    set P₂ := (m - 1 - r₀) / 2
    let MA : Finset ℕ := if r₀ % 2 = 0 then Finset.range (D + 1) else {0}
    let MB : Finset ℕ := if (m + r₀) % 2 = 0 then Finset.range D else {0}
    let PA := kunzPairChainSetA D r₀ a₁
    let PB := kunzPairChainSetB D m r₀ a₁
    let Target := (MA ×ˢ MB) ×ˢ (PA ×ˢ PB)
    let wMA : ℕ → ℝ := fun a ↦ if r₀ % 2 = 0 then z ^ (a + 1) else 1
    let wMB : ℕ → ℝ := fun b ↦ if (m + r₀) % 2 = 0 then z ^ (b + 1) else 1
    let wTarget : (ℕ × ℕ) × ((Fin P₁ → Fin (D + 1) × Fin (D + 1)) ×
        (Fin P₂ → Fin D × Fin D)) → ℝ := fun t ↦
      z ^ (D + 1) * wMA t.1.1 * wMB t.1.2 *
        (∏ k : Fin P₁, z ^ (2 + (t.2.1 k).1.val + (t.2.1 k).2.val)) *
        (∏ k : Fin P₂, z ^ (2 + (t.2.2 k).1.val + (t.2.2 k).2.val))
    let clampA : ℕ → Fin (D + 1) := fun x ↦ ⟨min x D, by omega⟩
    let clampB : ℕ → Fin D := fun x ↦ ⟨min x (D - 1), by omega⟩
    let Φ : AddSubmonoid ℕ → (ℕ × ℕ) × ((Fin P₁ → Fin (D + 1) × Fin (D + 1)) ×
        (Fin P₂ → Fin D × Fin D)) := fun S ↦
      ((if r₀ % 2 = 0 then kunzCoord S (r₀ / 2) else 0,
        if (m + r₀) % 2 = 0 then kunzCoord S ((m + r₀) / 2) else 0),
       (fun k ↦ (clampA (kunzCoord S (k.val + 1)), clampA (kunzCoord S (r₀ - (k.val + 1)))),
        fun k ↦ (clampB (kunzCoord S (r₀ + k.val + 1)), clampB (kunzCoord S (m - 1 - k.val)))))
    have hS_props : ∀ S ∈ Sset,
        kunzCoord S r₀ = D ∧
        (∀ r ∈ Finset.Ico 1 r₀,
          kunzCoord S r ≤ D ∧ D - 1 ≤ kunzCoord S r + kunzCoord S (r₀ - r)) ∧
        (∀ r ∈ Finset.Ico (r₀ + 1) m,
          kunzCoord S r ≤ D - 1 ∧ D - 2 ≤ kunzCoord S r + kunzCoord S (m + r₀ - r)) ∧
        (∀ r, r + a₁ < m → kunzCoord S (r + a₁) ≤ kunzCoord S r + 1) := by
      intro S hS
      have hSne : S ≠ ⊤ := by
        intro htop
        have h2 := hS.2.2.1
        rw [htop, numericalConductor_top] at h2
        omega
      have hSF : S.numericalConductor - 1 = F := by
        have h2 := hS.2.2.1
        omega
      have hcS := frobenius_kunzCoord_constraints hS.1.1 hSne
      dsimp only at hcS
      rw [hS.2.1, hSF, hD_eq] at hcS
      refine ⟨hcS.2.2.1, hcS.2.2.2.1, hcS.2.2.2.2, fun r hr_add ↦ ?_⟩
      have hadd := kunzCoord_add_le hS.1.1 (r₁ := r) (r₂ := a₁) (hS.2.1.symm ▸ hr_add)
      rw [hS.2.2.2.1, add_zero] at hadd
      exact hadd
    have hzg_target : z ^ g * (Sset.ncard : ℝ) ≤ ∑ t ∈ Target, wTarget t := by
      rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum_of_injOn Φ ?_ (Finset.image_subset_iff.mpr ?_) (fun S hSm ↦ ?_)
        (fun t _ _ ↦ ?_)
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
        obtain ⟨hdr₁, hA₁, hB₁, _⟩ := hS_props S₁ hS₁
        obtain ⟨hdr₂, hA₂, hB₂, _⟩ := hS_props S₂ hS₂
        have hmA : (Φ S₁).1.1 = (Φ S₂).1.1 := congr_arg (fun x ↦ x.1.1) heq
        have hmB : (Φ S₁).1.2 = (Φ S₂).1.2 := congr_arg (fun x ↦ x.1.2) heq
        have hpA : (Φ S₁).2.1 = (Φ S₂).2.1 := congr_arg (fun x ↦ x.2.1) heq
        have hpB : (Φ S₁).2.2 = (Φ S₂).2.2 := congr_arg (fun x ↦ x.2.2) heq
        refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁.1.1 hS₂.1.1
          (hS₁.2.1.trans hS₂.2.1.symm) fun r hr ↦ ?_
        rw [hS₁.2.1, Finset.mem_Ico] at hr
        by_cases hir₀_lt : r < r₀
        · have hle₁ := (hA₁ r (Finset.mem_Ico.mpr ⟨hr.1, hir₀_lt⟩)).1
          have hle₂ := (hA₂ r (Finset.mem_Ico.mpr ⟨hr.1, hir₀_lt⟩)).1
          by_cases hmid₁ : 2 * r = r₀
          · have hmod : r₀ % 2 = 0 := by omega
            dsimp only [Φ] at hmA
            rw [ite_eq_left hmod, ite_eq_left hmod] at hmA
            have hr_div : r₀ / 2 = r := by omega
            rwa [hr_div] at hmA
          · by_cases hlo : r ≤ P₁
            · have hk_lt : r - 1 < P₁ := by omega
              have hv := congr_arg (fun p ↦ p.1.val) (congr_fun hpA ⟨r - 1, hk_lt⟩)
              dsimp only [Φ, clampA] at hv
              rw [Nat.sub_add_cancel hr.1, min_eq_left hle₁, min_eq_left hle₂] at hv
              exact hv
            · have hk_lt : r₀ - r - 1 < P₁ := by
                dsimp only [P₁] at hlo ⊢
                omega
              have hv := congr_arg (fun p ↦ p.2.val) (congr_fun hpA ⟨r₀ - r - 1, hk_lt⟩)
              dsimp only [Φ, clampA] at hv
              have hidx : r₀ - (r₀ - r - 1 + 1) = r := by omega
              rw [hidx, min_eq_left hle₁, min_eq_left hle₂] at hv
              exact hv
        · by_cases hir₀_eq : r = r₀
          · rw [hir₀_eq, hdr₁, hdr₂]
          · have hir₀_gt : r₀ < r := by omega
            have hle₁ := (hB₁ r (Finset.mem_Ico.mpr ⟨by omega, hr.2⟩)).1
            have hle₂ := (hB₂ r (Finset.mem_Ico.mpr ⟨by omega, hr.2⟩)).1
            by_cases hmid₂ : 2 * r = m + r₀
            · have hmod : (m + r₀) % 2 = 0 := by omega
              dsimp only [Φ] at hmB
              rw [ite_eq_left hmod, ite_eq_left hmod] at hmB
              have hr_div : (m + r₀) / 2 = r := by omega
              rwa [hr_div] at hmB
            · by_cases hlo₂ : r ≤ r₀ + P₂
              · have hk_lt : r - r₀ - 1 < P₂ := by omega
                have hv := congr_arg (fun p ↦ p.1.val) (congr_fun hpB ⟨r - r₀ - 1, hk_lt⟩)
                dsimp only [Φ, clampB] at hv
                have hidx : r₀ + (r - r₀ - 1) + 1 = r := by omega
                rw [hidx, min_eq_left hle₁, min_eq_left hle₂] at hv
                exact hv
              · have hk_lt : m - 1 - r < P₂ := by
                  dsimp only [P₂] at hlo₂ ⊢
                  omega
                have hv := congr_arg (fun p ↦ p.2.val) (congr_fun hpB ⟨m - 1 - r, hk_lt⟩)
                dsimp only [Φ, clampB] at hv
                have hidx : m - 1 - (m - 1 - r) = r := by omega
                rw [hidx, min_eq_left hle₁, min_eq_left hle₂] at hv
                exact hv
      · intro S hSm
        rw [Set.Finite.mem_toFinset] at hSm
        obtain ⟨_, hSA, hSB, hstep⟩ := hS_props S hSm
        rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · dsimp only [MA, Φ]
          by_cases hmod : r₀ % 2 = 0
          · rw [ite_eq_left hmod, ite_eq_left hmod]
            have hle := (hSA (r₀ / 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            exact Finset.mem_range.mpr (by omega)
          · rw [ite_eq_right hmod, ite_eq_right hmod]
            exact Finset.mem_singleton_self 0
        · dsimp only [MB, Φ]
          by_cases hmod : (m + r₀) % 2 = 0
          · rw [ite_eq_left hmod, ite_eq_left hmod]
            have hle := (hSB ((m + r₀) / 2) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            exact Finset.mem_range.mpr (by omega)
          · rw [ite_eq_right hmod, ite_eq_right hmod]
            exact Finset.mem_singleton_self 0
        · dsimp only [PA]
          rw [mem_kunzPairChainSetA]
          have hvalA : ∀ k : Fin P₁,
              ((Φ S).2.1 k).1.val = kunzCoord S (k.val + 1) ∧
              ((Φ S).2.1 k).2.val = kunzCoord S (r₀ - (k.val + 1)) := by
            intro k
            have hk := k.isLt
            dsimp only [P₁] at hk
            have h₁ := (hSA (k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            have h₂ := (hSA (r₀ - (k.val + 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            dsimp only [Φ, clampA]
            exact ⟨min_eq_left h₁, min_eq_left h₂⟩
          refine ⟨fun k ↦ ?_, fun k heq ↦ ?_, fun k hlt ↦ ?_,
            fun k hlt1 hlt2 ↦ ?_, fun k k' hk' ↦ ?_⟩
          · rw [(hvalA k).1, (hvalA k).2]
            have hk := k.isLt
            exact (hSA (k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
          · rw [(hvalA k).1, heq, hSm.2.2.2.1]
          · rw [(hvalA k).1]
            exact hSm.2.2.2.2 (k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
          · rw [(hvalA k).2]
            have hk := k.isLt
            exact hSm.2.2.2.2 (r₀ - (k.val + 1)) (Finset.mem_Ico.mpr ⟨by omega, hlt2⟩)
          · rw [(hvalA k').1, (hvalA k).1, (hvalA k).2, (hvalA k').2]
            have hk := k.isLt
            have hk2 := k'.isLt
            have hs1 : k'.val + 1 = (k.val + 1) + a₁ := by omega
            have hs2 : r₀ - (k.val + 1) = (r₀ - (k'.val + 1)) + a₁ := by omega
            refine ⟨?_, ?_⟩
            · rw [hs1]
              exact hstep (k.val + 1) (by omega)
            · rw [hs2]
              exact hstep (r₀ - (k'.val + 1)) (by omega)
        · dsimp only [PB]
          rw [mem_kunzPairChainSetB]
          have hvalB : ∀ k : Fin P₂,
              ((Φ S).2.2 k).1.val = kunzCoord S (r₀ + k.val + 1) ∧
              ((Φ S).2.2 k).2.val = kunzCoord S (m - 1 - k.val) := by
            intro k
            have hk := k.isLt
            dsimp only [P₂] at hk
            have h₁ := (hSB (r₀ + k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            have h₂ := (hSB (m - 1 - k.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            dsimp only [Φ, clampB]
            exact ⟨min_eq_left h₁, min_eq_left h₂⟩
          refine ⟨fun k ↦ ?_, fun k hlt ↦ ?_, fun k k' hk' ↦ ?_⟩
          · rw [(hvalB k).1, (hvalB k).2]
            have hk := k.isLt
            have hsub : m + r₀ - (r₀ + k.val + 1) = m - 1 - k.val := by omega
            have hc := (hSB (r₀ + k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2
            rwa [hsub] at hc
          · rw [(hvalB k).1]
            exact hSm.2.2.2.2 (r₀ + k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
          · rw [(hvalB k').1, (hvalB k).1, (hvalB k).2, (hvalB k').2]
            have hk := k.isLt
            have hk2 := k'.isLt
            have hs1 : r₀ + k'.val + 1 = (r₀ + k.val + 1) + a₁ := by omega
            have hs2 : m - 1 - k.val = (m - 1 - k'.val) + a₁ := by omega
            rw [hs1, hs2]
            exact ⟨hstep (r₀ + k.val + 1) (by omega), hstep (m - 1 - k'.val) (by omega)⟩
      · rw [Set.Finite.mem_toFinset] at hSm
        obtain ⟨hdr, hSA, hSB, _⟩ := hS_props S hSm
        dsimp only [wTarget, wMA, wMB]
        rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
        let gFn : ℕ → ℕ := fun r ↦ kunzCoord S r + 1
        have htot : g = (∑ j ∈ Finset.range (r₀ - 1), gFn (j + 1)) + (D + 1) +
            ∑ j ∈ Finset.range (m - 1 - r₀), gFn (r₀ + 1 + j) := by
          have hg_sum := sum_Ico_kunzCoord_add_one_eq_numericalGenus hSm.1.1
          rw [hSm.2.1, hSm.1.2] at hg_sum
          rw [← hg_sum, ← Finset.sum_Ico_consecutive gFn hr₀_pos hr₀_lt.le]
          have hsplit : Finset.Ico r₀ m = insert r₀ (Finset.Ico (r₀ + 1) m) := by
            ext r
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hgr₀ : gFn r₀ = D + 1 := by
            dsimp only [gFn]
            rw [hdr]
          have hico1 : ∑ x ∈ Finset.Ico 1 r₀, gFn x =
              ∑ j ∈ Finset.range (r₀ - 1), gFn (j + 1) := by
            rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun j _ ↦ congr_arg gFn (by omega)
          have hico2 : ∑ x ∈ Finset.Ico (r₀ + 1) m, gFn x =
              ∑ j ∈ Finset.range (m - 1 - r₀), gFn (r₀ + 1 + j) := by
            rw [Finset.sum_Ico_eq_sum_range]
            have hlen : m - (r₀ + 1) = m - 1 - r₀ := by omega
            rw [hlen]
          rw [hgr₀, hico1, hico2]
          ring
        have hm1 : (if r₀ % 2 = 0 then z ^ ((Φ S).1.1 + 1) else 1) =
            z ^ (if (r₀ - 1) % 2 = 1 then gFn ((r₀ - 1) / 2 + 1) else 0) := by
          dsimp only [Φ, gFn]
          by_cases hmod : r₀ % 2 = 0
          · have hm' : (r₀ - 1) % 2 = 1 := by omega
            have hd' : (r₀ - 1) / 2 + 1 = r₀ / 2 := by omega
            rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hm', hd']
          · have hm' : (r₀ - 1) % 2 ≠ 1 := by omega
            rw [ite_eq_right hmod, ite_eq_right hm', pow_zero]
        have hm2 : (if (m + r₀) % 2 = 0 then z ^ ((Φ S).1.2 + 1) else 1) =
            z ^ (if (m - 1 - r₀) % 2 = 1 then gFn (r₀ + 1 + (m - 1 - r₀) / 2) else 0) := by
          dsimp only [Φ, gFn]
          by_cases hmod : (m + r₀) % 2 = 0
          · have hm' : (m - 1 - r₀) % 2 = 1 := by omega
            have hd' : r₀ + 1 + (m - 1 - r₀) / 2 = (m + r₀) / 2 := by omega
            rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hm', hd']
          · have hm' : (m - 1 - r₀) % 2 ≠ 1 := by omega
            rw [ite_eq_right hmod, ite_eq_right hm', pow_zero]
        have hp1 : (∑ k : Fin P₁, (2 + ((Φ S).2.1 k).1.val + ((Φ S).2.1 k).2.val)) =
            ∑ k ∈ Finset.range ((r₀ - 1) / 2), (gFn (k + 1) + gFn (r₀ - 1 - 1 - k + 1)) := by
          have hcongr : (∑ k : Fin P₁, (2 + ((Φ S).2.1 k).1.val + ((Φ S).2.1 k).2.val)) =
              ∑ k : Fin P₁, (gFn (k.val + 1) + gFn (r₀ - 1 - 1 - k.val + 1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := k.isLt
            dsimp only [P₁] at hk
            have h₁ := (hSA (k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            have h₂ := (hSA (r₀ - (k.val + 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            dsimp only [Φ, clampA, gFn]
            rw [min_eq_left h₁, min_eq_left h₂]
            have hidx : r₀ - 1 - 1 - k.val + 1 = r₀ - (k.val + 1) := by omega
            rw [hidx]
            omega
          rw [hcongr, Fin.sum_univ_eq_sum_range
            (fun k ↦ gFn (k + 1) + gFn (r₀ - 1 - 1 - k + 1)) P₁]
        have hp2 : (∑ k : Fin P₂, (2 + ((Φ S).2.2 k).1.val + ((Φ S).2.2 k).2.val)) =
            ∑ k ∈ Finset.range ((m - 1 - r₀) / 2),
              (gFn (r₀ + 1 + k) + gFn (r₀ + 1 + (m - 1 - r₀ - 1 - k))) := by
          have hcongr : (∑ k : Fin P₂, (2 + ((Φ S).2.2 k).1.val + ((Φ S).2.2 k).2.val)) =
              ∑ k : Fin P₂, (gFn (r₀ + 1 + k.val) + gFn (r₀ + 1 + (m - 1 - r₀ - 1 - k.val))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk := k.isLt
            dsimp only [P₂] at hk
            have h₁ := (hSB (r₀ + k.val + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            have h₂ := (hSB (m - 1 - k.val) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).1
            dsimp only [Φ, clampB, gFn]
            rw [min_eq_left h₁, min_eq_left h₂]
            have hidx1 : r₀ + 1 + k.val = r₀ + k.val + 1 := by omega
            have hidx2 : r₀ + 1 + (m - 1 - r₀ - 1 - k.val) = m - 1 - k.val := by omega
            rw [hidx1, hidx2]
            omega
          rw [hcongr, Fin.sum_univ_eq_sum_range
            (fun k ↦ gFn (r₀ + 1 + k) + gFn (r₀ + 1 + (m - 1 - r₀ - 1 - k))) P₂]
        rw [hm1, hm2, hp1, hp2]
        simp_rw [← pow_add]
        refine le_of_eq (congr_arg (z ^ ·) ?_)
        rw [htot, sum_range_reflection_split_deep (r₀ - 1) (fun j ↦ gFn (j + 1)),
          sum_range_reflection_split_deep (m - 1 - r₀) (fun j ↦ gFn (r₀ + 1 + j))]
        ring
      · dsimp only [wTarget, wMA, wMB]
        refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz_pos.le _) ?_) ?_)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _)
        · split_ifs
          · exact pow_nonneg hz_pos.le _
          · exact zero_le_one
        · split_ifs
          · exact pow_nonneg hz_pos.le _
          · exact zero_le_one
    -- Factor `∑ Target` into `z^(D+1) * sumMA * sumMB * sumPA * sumPB`:
    set sumPA := ∑ fA ∈ PA, ∏ k : Fin P₁, z ^ (2 + (fA k).1.val + (fA k).2.val)
    set sumPB := ∑ fB ∈ PB, ∏ k : Fin P₂, z ^ (2 + (fB k).1.val + (fB k).2.val)
    have hfact : ∑ t ∈ Target, wTarget t =
        z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) * sumPA * sumPB := by
      dsimp only [Target, wTarget, sumPA, sumPB]
      rw [Finset.sum_product, Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    have hmA_3 : ∑ a ∈ MA, wMA a ≤ 3 := by
      dsimp only [MA, wMA]
      by_cases hmod : r₀ % 2 = 0
      · simp only [hmod, ↓reduceIte]
        exact hmid_le
      · simp only [hmod, ↓reduceIte, Finset.sum_singleton]
        norm_num
    have hmB_3 : ∑ b ∈ MB, wMB b ≤ 3 := by
      dsimp only [MB, wMB]
      by_cases hmod : (m + r₀) % 2 = 0
      · simp only [hmod, ↓reduceIte]
        have hsub : Finset.range D ⊆ Finset.range (D + 1) :=
          Finset.range_mono (Nat.le_succ D)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ ↦ pow_nonneg hz_pos.le _)).trans hmid_le
      · simp only [hmod, ↓reduceIte, Finset.sum_singleton]
        norm_num
    have h9 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) ≤ 9 := by
      have hzD : z ^ (D + 1) ≤ 1 := pow_le_one₀ hz_pos.le hz_le1
      have hnnA : 0 ≤ ∑ a ∈ MA, wMA a := Finset.sum_nonneg fun a _ ↦ by
        dsimp only [wMA]
        split_ifs
        · exact pow_nonneg hz_pos.le _
        · exact zero_le_one
      have hnnB : 0 ≤ ∑ b ∈ MB, wMB b := Finset.sum_nonneg fun b _ ↦ by
        dsimp only [wMB]
        split_ifs
        · exact pow_nonneg hz_pos.le _
        · exact zero_le_one
      have h1 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) ≤ 1 * 3 :=
        mul_le_mul hzD hmA_3 hnnA zero_le_one
      have h2 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) ≤ (1 * 3) * 3 :=
        mul_le_mul h1 hmB_3 hnnB (by norm_num)
      linarith
    have hzg_9 : z ^ g * (Sset.ncard : ℝ) ≤ 9 * sumPA * sumPB := by
      rw [hfact] at hzg_target
      have hnnPA : 0 ≤ sumPA :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _
      have hnnPB : 0 ≤ sumPB :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz_pos.le _
      exact hzg_target.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hnnPA) hnnPB)
    have hcard_9 : (Sset.ncard : ℝ) ≤ 9 * (z_inv ^ g * sumPA * sumPB) := by
      have hmul := mul_le_mul_of_nonneg_left hzg_9 (pow_nonneg hz_inv_pos.le g)
      have hone : z_inv ^ g * z ^ g = 1 := by
        rw [← mul_pow, hzz, one_pow]
      calc
        (Sset.ncard : ℝ) = z_inv ^ g * z ^ g * (Sset.ncard : ℝ) := by rw [hone, one_mul]
        _ = z_inv ^ g * (z ^ g * (Sset.ncard : ℝ)) := by ring
        _ ≤ z_inv ^ g * (9 * sumPA * sumPB) := hmul
        _ = 9 * (z_inv ^ g * sumPA * sumPB) := by ring
    calc
      (Sset.ncard : ℝ) ≤ 9 * (z_inv ^ g * sumPA * sumPB) := hcard_9
      _ ≤ 9 * (8 * ((323 : ℝ) / 200) ^ g) := mul_le_mul_of_nonneg_left hchain (by norm_num)
      _ = 72 * ((323 : ℝ) / 200) ^ g := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne_set, Set.ncard_empty, Nat.cast_zero]
    positivity

private theorem card_fiber_zero_kunzCoord_le (g m F a₁ : ℕ) (hm : 2 ≤ m)
    (hD_ge : 3 ≤ F / m) (hD_le : F / m ≤ 4) (ha₁_pos : 1 ≤ a₁) (ha₁_lt : a₁ < m) :
    ({S ∈ numericalSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
      kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}.ncard : ℝ) ≤
      72 * ((323 : ℝ) / 200) ^ g := by
  by_cases hne : {S ∈ numericalSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
      kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have hne_top : S₀ ≠ ⊤ := by
      intro htop
      have h2 := hS₀.2.2.1
      rw [htop, numericalConductor_top] at h2
      omega
    have hF_eq : S₀.numericalConductor - 1 = F := by
      have h2 := hS₀.2.2.1
      omega
    have hcstr := frobenius_kunzCoord_constraints hS₀.1.1 hne_top
    dsimp only at hcstr
    rw [hS₀.2.1, hF_eq] at hcstr
    have hr₀_pos : 1 ≤ F % m := hcstr.1
    have hr₀_lt : F % m < m := hcstr.2.1
    have hD34 : F / m = 3 ∨ F / m = 4 := by omega
    rcases hD34 with hD3 | hD4
    · by_cases h920 : 9 * g ≤ 20 * m
      · exact card_fiber_zero_kunzCoord_with_z_le hm hD3 (by omega) (by omega) ha₁_pos ha₁_lt
          (z := 3 / 5) (z_inv := 5 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ])
          (prod_kunzPairChain_D3_hi_le hr₀_pos hr₀_lt ha₁_pos ha₁_lt h920)
      · exact card_fiber_zero_kunzCoord_with_z_le hm hD3 (by omega) (by omega) ha₁_pos ha₁_lt
          (z := 5 / 8) (z_inv := 8 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ])
          (prod_kunzPairChain_D3_lo_le hr₀_pos hr₀_lt ha₁_pos ha₁_lt (by omega))
    · exact card_fiber_zero_kunzCoord_with_z_le hm hD4 (by omega) (by omega) ha₁_pos ha₁_lt
        (z := 5 / 8) (z_inv := 8 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ])
        (prod_kunzPairChain_D4_le hr₀_pos hr₀_lt ha₁_pos ha₁_lt)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- For every genus `g : ℕ`, the number of numerical semigroups `S ∈ 𝒮_g` satisfying
`3 m(S) < c(S) ≤ 5 m(S)` is at most `300 * (g + 1)^3 * (323 / 200)^g`. -/
theorem ncard_conductor_three_four_multiplicity_le (g : ℕ) :
    ({S ∈ numericalSemigroupsOfGenus g |
      3 * S.numericalMultiplicity < S.numericalConductor ∧
      S.numericalConductor ≤ 5 * S.numericalMultiplicity}.ncard : ℝ) ≤
      300 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
  classical
  set Mid := {S ∈ numericalSemigroupsOfGenus g |
    3 * S.numericalMultiplicity < S.numericalConductor ∧
    S.numericalConductor ≤ 5 * S.numericalMultiplicity}
  set MidPos := {S ∈ Mid | ∀ r ∈ Finset.Ico 1 S.numericalMultiplicity, 1 ≤ kunzCoord S r}
  set MidZero := {S ∈ Mid | ∃ r ∈ Finset.Ico 1 S.numericalMultiplicity, kunzCoord S r = 0}
  have hfinMid : Mid.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hfinPos : MidPos.Finite := hfinMid.subset (fun _ h ↦ h.1)
  have hfinZero : MidZero.Finite := hfinMid.subset (fun _ h ↦ h.1)
  have hcov : Mid ⊆ MidPos ∪ MidZero := fun S hS ↦ by
    by_cases hall : ∀ r ∈ Finset.Ico 1 S.numericalMultiplicity, 1 ≤ kunzCoord S r
    · exact Or.inl ⟨hS, hall⟩
    · push Not at hall
      obtain ⟨r, hr, hlt1⟩ := hall
      exact Or.inr ⟨hS, r, hr, by omega⟩
  have hsplit_ncard : (Mid.ncard : ℝ) ≤ (MidPos.ncard : ℝ) + (MidZero.ncard : ℝ) := by
    have h1 : Mid.ncard ≤ (MidPos ∪ MidZero).ncard :=
      Set.ncard_le_ncard hcov (hfinPos.union hfinZero)
    have h2 : (MidPos ∪ MidZero).ncard ≤ MidPos.ncard + MidZero.ncard :=
      Set.ncard_union_le MidPos MidZero
    exact_mod_cast h1.trans h2
  have hm_ge2 : ∀ S ∈ Mid, 2 ≤ S.numericalMultiplicity := fun S hS ↦ by
    have hm_pos := numericalMultiplicity_pos hS.1.1
    by_contra hlt2
    have hm1 : S.numericalMultiplicity = 1 := by omega
    have htop : S = ⊤ := top_unique fun n _ ↦ by
      have h1 : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hS.1.1
      simpa using S.nsmul_mem h1 n
    have hgt := hS.2.1
    rw [htop, numericalConductor_top] at hgt
    omega
  -- Part 1: Bound `MidPos.ncard ≤ (g + 1) * (323 / 200)^g`.
  have hpos_bound : (MidPos.ncard : ℝ) ≤ ((g : ℝ) + 1) * ((323 : ℝ) / 200) ^ g := by
    have hmaps : ∀ S ∈ hfinPos.toFinset, S.numericalMultiplicity ∈ Finset.Icc 2 (g + 1) := by
      intro S hSm
      rw [Set.Finite.mem_toFinset] at hSm
      exact Finset.mem_Icc.mpr ⟨hm_ge2 S hSm.1,
        numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSm.1.1⟩
    rw [Set.ncard_eq_toFinset_card _ hfinPos, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum]
    have hterm : ∀ m ∈ Finset.Icc 2 (g + 1),
        (((hfinPos.toFinset.filter (fun S ↦ S.numericalMultiplicity = m)).card : ℕ) : ℝ) ≤
          ((323 : ℝ) / 200) ^ g := by
      intro m hm_mem
      rw [Finset.mem_Icc] at hm_mem
      have hfin_fib : {S ∈ numericalSemigroupsOfGenus g |
          S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 5 * m ∧
          ∀ r ∈ Finset.Ico 1 m, 1 ≤ kunzCoord S r}.Finite :=
        (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
      have hle_fib : (hfinPos.toFinset.filter (fun S ↦ S.numericalMultiplicity = m)).card ≤
          {S ∈ numericalSemigroupsOfGenus g |
            S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 5 * m ∧
            ∀ r ∈ Finset.Ico 1 m, 1 ≤ kunzCoord S r}.ncard := by
        rw [Set.ncard_eq_toFinset_card _ hfin_fib]
        refine Finset.card_le_card fun S hS ↦ ?_
        rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hS
        rw [Set.Finite.mem_toFinset]
        refine ⟨hS.1.1.1, hS.2, ?_, ?_⟩
        · rw [← hS.2]
          exact hS.1.1.2.2
        · rw [← hS.2]
          exact hS.1.2
      exact (Nat.cast_le.mpr hle_fib).trans (card_fiber_all_pos_kunzCoord_le g m hm_mem.1)
    calc
      ∑ m ∈ Finset.Icc 2 (g + 1),
          (((hfinPos.toFinset.filter (fun S ↦ S.numericalMultiplicity = m)).card : ℕ) : ℝ)
          ≤ ∑ _m ∈ Finset.Icc 2 (g + 1), ((323 : ℝ) / 200) ^ g := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 2 (g + 1)).card : ℝ) * ((323 : ℝ) / 200) ^ g := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((g : ℝ) + 1) * ((323 : ℝ) / 200) ^ g := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : (Finset.Icc 2 (g + 1)).card = g := by
              rw [Nat.card_Icc]
              omega
            rw [hcard]
            linarith
  -- Part 2: Bound `MidZero.ncard ≤ 144 * (g + 1)^3 * (323 / 200)^g`.
  let minZero : AddSubmonoid ℕ → ℕ := fun S ↦
    sInf {r : ℕ | r ∈ Finset.Ico 1 S.numericalMultiplicity ∧ kunzCoord S r = 0}
  have hminZero_spec : ∀ S ∈ MidZero,
      1 ≤ minZero S ∧ minZero S < S.numericalMultiplicity ∧
      kunzCoord S (minZero S) = 0 ∧
      ∀ r ∈ Finset.Ico 1 (minZero S), 1 ≤ kunzCoord S r := by
    intro S hS
    have hex : {r : ℕ | r ∈ Finset.Ico 1 S.numericalMultiplicity ∧ kunzCoord S r = 0}.Nonempty :=
      hS.2
    have hmem := Nat.sInf_mem hex
    change minZero S ∈ Finset.Ico 1 S.numericalMultiplicity ∧ kunzCoord S (minZero S) = 0 at hmem
    rw [Finset.mem_Ico] at hmem
    refine ⟨hmem.1.1, hmem.1.2, hmem.2, fun r hr ↦ ?_⟩
    rw [Finset.mem_Ico] at hr
    by_contra hlt1
    have hk0 : kunzCoord S r = 0 := by omega
    have hle : minZero S ≤ r := Nat.sInf_le
      ⟨Finset.mem_Ico.mpr ⟨hr.1, hr.2.trans hmem.1.2⟩, hk0⟩
    omega
  let triples := (Finset.Icc 2 (g + 1) ×ˢ Finset.range (2 * g)) ×ˢ Finset.Icc 1 g
  have hzero_bound : (MidZero.ncard : ℝ) ≤
      144 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
    have hmaps : ∀ S ∈ hfinZero.toFinset,
        ((S.numericalMultiplicity, S.numericalConductor - 1), minZero S) ∈ triples := by
      intro S hSm
      rw [Set.Finite.mem_toFinset] at hSm
      obtain ⟨ha1_pos, ha1_lt, _, _⟩ := hminZero_spec S hSm
      have hm_le := numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSm.1.1
      have hc_le : S.numericalConductor ≤ 2 * g := by
        have h := numericalConductor_le_two_mul_numericalGenus S
        rwa [hSm.1.1.2] at h
      have hgt := hSm.1.2.1
      have hm2 := hm_ge2 S hSm.1
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_Icc]
      dsimp only
      exact ⟨⟨⟨hm2, hm_le⟩, by omega⟩, ⟨ha1_pos, by omega⟩⟩
    rw [Set.ncard_eq_toFinset_card _ hfinZero, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum]
    have hterm : ∀ t ∈ triples,
        (((hfinZero.toFinset.filter (fun S ↦
          ((S.numericalMultiplicity, S.numericalConductor - 1), minZero S) = t)).card : ℕ) : ℝ) ≤
          72 * ((323 : ℝ) / 200) ^ g := by
      intro t ht
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
        Finset.mem_Icc] at ht
      set m := t.1.1
      set F := t.1.2
      set a₁ := t.2
      by_cases hvalid : 3 ≤ F / m ∧ F / m ≤ 4 ∧ a₁ < m
      · have hfin_fib : {S ∈ numericalSemigroupsOfGenus g |
            S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
            kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}.Finite :=
          (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
        have hle_fib : (hfinZero.toFinset.filter (fun S ↦
            ((S.numericalMultiplicity, S.numericalConductor - 1), minZero S) = t)).card ≤
            {S ∈ numericalSemigroupsOfGenus g |
              S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1 ∧
              kunzCoord S a₁ = 0 ∧ ∀ r ∈ Finset.Ico 1 a₁, 1 ≤ kunzCoord S r}.ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfin_fib]
          refine Finset.card_le_card fun S hS ↦ ?_
          rw [Finset.mem_filter, Set.Finite.mem_toFinset, Prod.ext_iff, Prod.ext_iff] at hS
          rw [Set.Finite.mem_toFinset]
          obtain ⟨_, _, hk0, hpos⟩ := hminZero_spec S hS.1
          have hgt := hS.1.1.2.1
          have hm_eq : S.numericalMultiplicity = m := hS.2.1.1
          have hF_eq : S.numericalConductor - 1 = F := hS.2.1.2
          have ha_eq : minZero S = a₁ := hS.2.2
          rw [ha_eq] at hk0 hpos
          exact ⟨hS.1.1.1, hm_eq, by omega, hk0, hpos⟩
        exact (Nat.cast_le.mpr hle_fib).trans
          (card_fiber_zero_kunzCoord_le g m F a₁ ht.1.1.1 hvalid.1 hvalid.2.1 ht.2.1 hvalid.2.2)
      · have hempty : hfinZero.toFinset.filter (fun S ↦
            ((S.numericalMultiplicity, S.numericalConductor - 1), minZero S) = t) = ∅ := by
          ext S
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Prod.ext_iff,
            Finset.notMem_empty, iff_false, not_and]
          rintro hSm ⟨hm_eq, hF_eq⟩ ha_eq
          obtain ⟨_, ha_lt, _, _⟩ := hminZero_spec S hSm
          have hgt3 := hSm.1.2.1
          have hle5 := hSm.1.2.2
          have hm_pos : 0 < m := by omega
          have hd3 : 3 ≤ F / m := (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
          have hd4 : F / m ≤ 4 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm_pos).mpr (by omega))
          exact hvalid ⟨hd3, hd4, by omega⟩
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        positivity
    calc
      ∑ t ∈ triples,
          (((hfinZero.toFinset.filter (fun S ↦
            ((S.numericalMultiplicity, S.numericalConductor - 1), minZero S) = t)).card : ℕ) : ℝ)
          ≤ ∑ _t ∈ triples, 72 * ((323 : ℝ) / 200) ^ g := Finset.sum_le_sum hterm
      _ = (triples.card : ℝ) * (72 * ((323 : ℝ) / 200) ^ g) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * ((g : ℝ) + 1) ^ 3) * (72 * ((323 : ℝ) / 200) ^ g) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc1 : (Finset.Icc 2 (g + 1)).card = g := by
              rw [Nat.card_Icc]
              omega
            have hc2 : (Finset.Icc 1 g).card = g := by
              rw [Nat.card_Icc]
              omega
            have hcard : triples.card = g * (2 * g) * g := by
              dsimp only [triples]
              rw [Finset.card_product, Finset.card_product, hc1, Finset.card_range, hc2]
            rw [hcard]
            push_cast
            have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
            nlinarith [sq_nonneg (g : ℝ)]
      _ = 144 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by ring
  calc
    (Mid.ncard : ℝ) ≤ (MidPos.ncard : ℝ) + (MidZero.ncard : ℝ) := hsplit_ncard
    _ ≤ ((g : ℝ) + 1) * ((323 : ℝ) / 200) ^ g +
          144 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g :=
        add_le_add hpos_bound hzero_bound
    _ ≤ 300 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
        have hpoly : (g : ℝ) + 1 ≤ 156 * ((g : ℝ) + 1) ^ 3 := by
          have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
          nlinarith [sq_nonneg (g : ℝ)]
        have hpow_nn : (0 : ℝ) ≤ ((323 : ℝ) / 200) ^ g := by positivity
        nlinarith

/-- For every genus `g : ℕ`, `|deepSemigroupsOfGenus g| ≤ 306 * (g + 1)^3 * (323 / 200)^g`. -/
theorem ncard_deepSemigroupsOfGenus_le (g : ℕ) :
    ((deepSemigroupsOfGenus g).ncard : ℝ) ≤
      306 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
  set Mid := {S ∈ numericalSemigroupsOfGenus g |
    3 * S.numericalMultiplicity < S.numericalConductor ∧
    S.numericalConductor ≤ 5 * S.numericalMultiplicity}
  set Tail := {S ∈ numericalSemigroupsOfGenus g |
    5 * S.numericalMultiplicity < S.numericalConductor}
  have hfinMid : Mid.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hfinTail : Tail.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  have hcov : deepSemigroupsOfGenus g ⊆ Mid ∪ Tail := fun S hS ↦ by
    by_cases h5 : S.numericalConductor ≤ 5 * S.numericalMultiplicity
    · exact Or.inl ⟨hS.1, hS.2, h5⟩
    · exact Or.inr ⟨hS.1, by omega⟩
  have hsplit : ((deepSemigroupsOfGenus g).ncard : ℝ) ≤ (Mid.ncard : ℝ) + (Tail.ncard : ℝ) := by
    have h1 : (deepSemigroupsOfGenus g).ncard ≤ (Mid ∪ Tail).ncard :=
      Set.ncard_le_ncard hcov (hfinMid.union hfinTail)
    have h2 : (Mid ∪ Tail).ncard ≤ Mid.ncard + Tail.ncard := Set.ncard_union_le Mid Tail
    exact_mod_cast h1.trans h2
  have htail : (Tail.ncard : ℝ) ≤ 6 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
    calc
      (Tail.ncard : ℝ) ≤ 6 * ((g : ℝ) + 1) ^ 2 * ((8 : ℝ) / 5) ^ g :=
        ncard_conductor_gt_five_mul_multiplicity_le g
      _ ≤ 6 * ((g : ℝ) + 1) ^ 3 * ((8 : ℝ) / 5) ^ g := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
        nlinarith [sq_nonneg (g : ℝ)]
      _ ≤ 6 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g := by
        refine mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by norm_num) g) (by positivity)
  have hmid := ncard_conductor_three_four_multiplicity_le g
  linarith

/-- Zhai's exponential tail theorem: the count of numerical semigroups of genus `g` with
`3 m(S) < c(S)` is `o(φ^g)` as `g → ∞`. -/
theorem tendsto_ncard_deepSemigroupsOfGenus_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦ ((deepSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g)
      Filter.atTop (nhds 0) := by
  set r : ℝ := ((323 : ℝ) / 200) / Real.goldenRatio
  have hr_nn : 0 ≤ r := div_nonneg (by norm_num) Real.goldenRatio_pos.le
  have hr_lt : r < 1 := by
    rw [div_lt_one Real.goldenRatio_pos, Real.goldenRatio]
    have h5 : (2.236 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlim_poly : Filter.Tendsto
      (fun g : ℕ ↦ 306 * ((g : ℝ) + 1) ^ 3 * r ^ g) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) ^ 0 * r ^ g) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_nn hr_lt
    have h2 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr_nn hr_lt
    have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 hr_nn hr_lt
    have hcomb := (((h3.add (h2.const_mul 3)).add (h1.const_mul 3)).add h0).const_mul 306
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun g ↦ ?_
    ring
  refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg Real.goldenRatio_pos.le _)) (fun g ↦ ?_) hlim_poly
  have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
  calc
    ((deepSemigroupsOfGenus g).ncard : ℝ) / Real.goldenRatio ^ g
        ≤ (306 * ((g : ℝ) + 1) ^ 3 * ((323 : ℝ) / 200) ^ g) / Real.goldenRatio ^ g :=
          div_le_div_of_nonneg_right (ncard_deepSemigroupsOfGenus_le g) hφ_pos.le
    _ = 306 * ((g : ℝ) + 1) ^ 3 * r ^ g := by
          rw [mul_div_assoc, ← div_pow]

end PaperLib.AddSubmonoid
