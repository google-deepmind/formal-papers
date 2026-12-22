module

public import PaperLib.Probability.SteinMethod.CombinatorialCLT.ConditionalSwap

/-!
# Submatrix Conditioning and Concentration for Linear Permutation Statistics

Conditioning a uniform random permutation $\pi$ on `Fin n` on two distinct fixed assignments
$\pi(i) = p$ and $\pi(k) = j$ ($i \neq k$, $p \neq j$) produces a uniform random permutation on
$\mathrm{Fin}\ (n - 2)$. Applying double centering to the $(n - 2) \times (n - 2)$ complementary
submatrix transfers both the $L^1$ moment bound and the Stein-method interval concentration
inequality from `ExchangeablePair` to the conditional law of `permLinearStat a`.

## Main declarations

- `ProbabilityTheory.cond_submatrix_W_and_conc_le`: conditional $L^1$ remainder bound and
  conditional interval concentration bound on $\{ \pi \mid \pi(i) = p \wedge \pi(k) = j \}$ for
  $n \ge 1000$ and $\Lambda / n \le 1 / 451$.

## References

* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace ProbabilityTheory

section SubmatrixConcentration

private abbrev erase2 {n : ℕ} (i k : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase i).erase k

private lemma card_erase2_eq {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    #(erase2 i k) = n - 2 := by
  rw [erase2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  rfl

private lemma sum_equiv_erase2 {n m : ℕ} {i k : Fin n}
    (e : Fin m ≃ {x : Fin n // x ∈ erase2 i k}) (f : Fin n → ℝ) :
    ∑ r : Fin m, f (e r).val = ∑ x ∈ erase2 i k, f x := by
  rw [Fintype.sum_equiv e (fun r ↦ f (e r).val) (fun x : {x // x ∈ erase2 i k} ↦ f x.val)
    (fun _ ↦ rfl), Finset.sum_coe_sort]

private def submatrixLift {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j})
    (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun := fun x ↦
    if x = i then p else if x = k then j else
      if hx : x ∈ erase2 i k then (eV (σ (eU.symm ⟨x, hx⟩))).val else p
  invFun := fun y ↦
    if y = p then i else if y = j then k else
      if hy : y ∈ erase2 p j then (eU (σ.symm (eV.symm ⟨y, hy⟩))).val else i
  left_inv := fun x ↦ by
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxk : x = k
      · subst hxk; simp [hik.symm, hpj.symm]
      · have hxU : x ∈ erase2 i k :=
          Finset.mem_erase.mpr ⟨hxk, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
        have hyV : (eV (σ (eU.symm ⟨x, hxU⟩))).val ∈ erase2 p j := (eV _).property
        have hyp : (eV (σ (eU.symm ⟨x, hxU⟩))).val ≠ p :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hyV).2).1
        have hyj : (eV (σ (eU.symm ⟨x, hxU⟩))).val ≠ j := (Finset.mem_erase.mp hyV).1
        simp [hxi, hxk, hxU, hyp, hyj, hyV]
  right_inv := fun y ↦ by
    by_cases hyp : y = p
    · subst hyp; simp
    · by_cases hyj : y = j
      · subst hyj; simp [hpj.symm, hik.symm]
      · have hyV : y ∈ erase2 p j :=
          Finset.mem_erase.mpr ⟨hyj, Finset.mem_erase.mpr ⟨hyp, Finset.mem_univ y⟩⟩
        have hxU : (eU (σ.symm (eV.symm ⟨y, hyV⟩))).val ∈ erase2 i k := (eU _).property
        have hxi : (eU (σ.symm (eV.symm ⟨y, hyV⟩))).val ≠ i :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1
        have hxk : (eU (σ.symm (eV.symm ⟨y, hyV⟩))).val ≠ k := (Finset.mem_erase.mp hxU).1
        simp [hyp, hyj, hyV, hxi, hxk, hxU]

private lemma submatrixLift_i {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (σ : Equiv.Perm (Fin m)) :
    submatrixLift hik hpj eU eV σ i = p := by simp [submatrixLift]

private lemma submatrixLift_k {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (σ : Equiv.Perm (Fin m)) :
    submatrixLift hik hpj eU eV σ k = j := by simp [submatrixLift, hik.symm]

private lemma submatrixLift_U {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (σ : Equiv.Perm (Fin m)) (x : Fin m) :
    submatrixLift hik hpj eU eV σ (eU x).val = (eV (σ x)).val := by
  have hxU : (eU x).val ∈ erase2 i k := (eU x).property
  have hxi : (eU x).val ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hxU).2).1
  have hxk : (eU x).val ≠ k := (Finset.mem_erase.mp hxU).1
  simp [submatrixLift, hxi, hxk]

private lemma submatrixLift_injective {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) :
    Function.Injective (submatrixLift hik hpj eU eV) := fun σ₁ σ₂ h ↦ by
  apply Equiv.ext; intro x
  have h1 := congrArg (fun τ : Equiv.Perm (Fin n) ↦ τ (eU x).val) h
  rw [submatrixLift_U, submatrixLift_U] at h1
  exact eV.injective (Subtype.ext h1)

private lemma submatrixLift_surjective {n m : ℕ} {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j})
    (π : Equiv.Perm (Fin n)) (hπ : π i = p ∧ π k = j) :
    ∃ σ : Equiv.Perm (Fin m), submatrixLift hik hpj eU eV σ = π := by
  have hmapU (x : {x : Fin n // x ∈ erase2 i k}) : π x.val ∈ erase2 p j := by
    have hxi : x.val ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp x.property).2).1
    have hxk : x.val ≠ k := (Finset.mem_erase.mp x.property).1
    exact Finset.mem_erase.mpr ⟨fun h ↦ hxk (π.injective (h.trans hπ.2.symm)),
      Finset.mem_erase.mpr ⟨fun h ↦ hxi (π.injective (h.trans hπ.1.symm)), Finset.mem_univ _⟩⟩
  have hmapV (y : {y : Fin n // y ∈ erase2 p j}) : π⁻¹ y.val ∈ erase2 i k := by
    have hyp : y.val ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp y.property).2).1
    have hyj : y.val ≠ j := (Finset.mem_erase.mp y.property).1
    refine Finset.mem_erase.mpr ⟨fun h ↦ hyj ?_,
      Finset.mem_erase.mpr ⟨fun h ↦ hyp ?_, Finset.mem_univ _⟩⟩
    · simpa [hπ.2] using congrArg π h
    · simpa [hπ.1] using congrArg π h
  let σ : Equiv.Perm (Fin m) :=
    { toFun := fun x ↦ eV.symm ⟨π (eU x).val, hmapU (eU x)⟩
      invFun := fun y ↦ eU.symm ⟨π⁻¹ (eV y).val, hmapV (eV y)⟩
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp }
  refine ⟨σ, Equiv.ext fun x ↦ ?_⟩
  by_cases hxi : x = i
  · subst hxi; rw [submatrixLift_i, hπ.1]
  · by_cases hxk : x = k
    · subst hxk; rw [submatrixLift_k, hπ.2]
    · have hxU : x ∈ erase2 i k :=
        Finset.mem_erase.mpr ⟨hxk, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
      have h1 := submatrixLift_U hik hpj eU eV σ (eU.symm ⟨x, hxU⟩)
      simp only [Equiv.apply_symm_apply, σ, Equiv.coe_fn_mk] at h1
      exact h1

private lemma integral_cond_submatrix_eq {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    [MeasurableSpace (Equiv.Perm (Fin (n - 2)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (n - 2)))]
    {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j})
    (F : Equiv.Perm (Fin n) → ℝ) :
    ∫ π, (if π i = p ∧ π k = j then F π else 0) ∂Equiv.Perm.uniformMeasure (Fin n) =
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∫ σ, F (submatrixLift hik hpj eU eV σ) ∂Equiv.Perm.uniformMeasure (Fin (n - 2)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Equiv.Perm.integral_uniformMeasure, Equiv.Perm.integral_uniformMeasure, smul_eq_mul,
    smul_eq_mul, Fintype.card_fin, Fintype.card_fin, ← Finset.sum_filter]
  have hbij :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ π i = p ∧ π k = j), F π =
      ∑ σ : Equiv.Perm (Fin (n - 2)), F (submatrixLift hik hpj eU eV σ) :=
    (Finset.sum_bij (fun σ _ ↦ submatrixLift hik hpj eU eV σ)
      (fun σ _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, submatrixLift_i hik hpj eU eV σ, submatrixLift_k hik hpj eU eV σ⟩)
      (fun _ _ _ _ h ↦ submatrixLift_injective hik hpj eU eV h)
      (fun π hπ ↦ by
        obtain ⟨σ, rfl⟩ := submatrixLift_surjective hik hpj eU eV π (Finset.mem_filter.mp hπ).2
        exact ⟨σ, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
    have hn_eq : n = (n - 2) + 2 := by omega
    rw [hn_eq, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfac]
  have hm_ne : ((n - 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn_pos.ne', hn1_pos.ne', hm_ne]

private def submatrixA {n m : ℕ} {i k p j : Fin n} (a : Fin n → Fin n → ℝ)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (r s : Fin m) : ℝ :=
  a (eU r).val (eV s).val

private def submatrixRMean {m : ℕ} (aSub : Fin m → Fin m → ℝ) (r : Fin m) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, aSub r s

private def submatrixCMean {m : ℕ} (aSub : Fin m → Fin m → ℝ) (s : Fin m) : ℝ :=
  (1 / (m : ℝ)) * ∑ r : Fin m, aSub r s

private def submatrixGMean {m : ℕ} (aSub : Fin m → Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ) ^ 2) * ∑ r : Fin m, ∑ s : Fin m, aSub r s

private def submatrixCentered {m : ℕ} (aSub : Fin m → Fin m → ℝ) (r s : Fin m) : ℝ :=
  aSub r s - submatrixRMean aSub r - submatrixCMean aSub s + submatrixGMean aSub

private lemma sum_submatrix_sq_identity {m : ℕ} (hm : 1 ≤ m) (aSub : Fin m → Fin m → ℝ) :
    ∑ r : Fin m, ∑ s : Fin m, submatrixCentered aSub r s ^ 2 =
      (∑ r : Fin m, ∑ s : Fin m, aSub r s ^ 2) -
        (m : ℝ) * (∑ r : Fin m, submatrixRMean aSub r ^ 2) -
        (m : ℝ) * (∑ s : Fin m, submatrixCMean aSub s ^ 2) +
        (m : ℝ) ^ 2 * submatrixGMean aSub ^ 2 := by
  let rMean := submatrixRMean aSub
  let cMean := submatrixCMean aSub
  let gMean := submatrixGMean aSub
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsum_r : ∑ r : Fin m, rMean r = (m : ℝ) * gMean := by
    simp only [rMean, gMean, submatrixRMean, submatrixGMean, ← Finset.mul_sum]
    field_simp [hm_pos.ne']
  have hsum_c : ∑ s : Fin m, cMean s = (m : ℝ) * gMean := by
    simp only [cMean, gMean, submatrixCMean, submatrixGMean, ← Finset.mul_sum]
    rw [Finset.sum_comm]; field_simp [hm_pos.ne']
  have hsum_a : ∑ r : Fin m, ∑ s : Fin m, aSub r s = (m : ℝ) ^ 2 * gMean := by
    simp only [gMean, submatrixGMean]; field_simp [hm_pos.ne']
  have hexp (r s : Fin m) : submatrixCentered aSub r s ^ 2 =
      (aSub r s ^ 2 + rMean r ^ 2 + cMean s ^ 2 + gMean ^ 2) +
      (2 * aSub r s * gMean + 2 * rMean r * cMean s) -
      (2 * aSub r s * rMean r + 2 * aSub r s * cMean s +
        2 * rMean r * gMean + 2 * cMean s * gMean) := by
    simp only [submatrixCentered, rMean, cMean, gMean]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hr1 : ∑ r : Fin m, ∑ _s : Fin m, rMean r ^ 2 = (m : ℝ) * ∑ r : Fin m, rMean r ^ 2 := by
    simp [Finset.mul_sum]
  have hc1 : ∑ _r : Fin m, ∑ s : Fin m, cMean s ^ 2 = (m : ℝ) * ∑ s : Fin m, cMean s ^ 2 := by simp
  have hg1 : ∑ _r : Fin m, ∑ _s : Fin m, gMean ^ 2 = (m : ℝ) ^ 2 * gMean ^ 2 := by simp; ring
  have ha_r : ∑ r : Fin m, ∑ s : Fin m, 2 * aSub r s * rMean r =
      2 * (m : ℝ) * ∑ r : Fin m, rMean r ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show ∑ s : Fin m, 2 * aSub r s * rMean r = (2 * rMean r) * ∑ s : Fin m, aSub r s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ s : Fin m, aSub r s = (m : ℝ) * rMean r by
        simp only [rMean, submatrixRMean]; field_simp [hm_pos.ne']]
    ring
  have ha_c : ∑ r : Fin m, ∑ s : Fin m, 2 * aSub r s * cMean s =
      2 * (m : ℝ) * ∑ s : Fin m, cMean s ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [show ∑ r : Fin m, 2 * aSub r s * cMean s = (2 * cMean s) * ∑ r : Fin m, aSub r s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ r : Fin m, aSub r s = (m : ℝ) * cMean s by
        simp only [cMean, submatrixCMean]; field_simp [hm_pos.ne']]
    ring
  have ha_g : ∑ r : Fin m, ∑ s : Fin m, 2 * aSub r s * gMean = 2 * (m : ℝ) ^ 2 * gMean ^ 2 := by
    have h1 : ∑ r : Fin m, ∑ s : Fin m, 2 * aSub r s * gMean =
        (2 * gMean) * ∑ r : Fin m, ∑ s : Fin m, aSub r s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hsum_a]; ring
  have hrc : ∑ r : Fin m, ∑ s : Fin m, 2 * rMean r * cMean s = 2 * (m : ℝ) ^ 2 * gMean ^ 2 := by
    have h1 : ∑ r : Fin m, ∑ s : Fin m, 2 * rMean r * cMean s =
        2 * (∑ r : Fin m, rMean r) * ∑ s : Fin m, cMean s := by
      calc ∑ r : Fin m, ∑ s : Fin m, 2 * rMean r * cMean s
          = ∑ r : Fin m, (2 * rMean r) * ∑ s : Fin m, cMean s :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ r : Fin m, 2 * rMean r) * ∑ s : Fin m, cMean s := (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ r : Fin m, rMean r) * ∑ s : Fin m, cMean s := by rw [← Finset.mul_sum]
    rw [h1, hsum_r, hsum_c]; ring
  have hrg : ∑ r : Fin m, ∑ _s : Fin m, 2 * rMean r * gMean = 2 * (m : ℝ) ^ 2 * gMean ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ r : Fin m, (m : ℝ) * (2 * rMean r * gMean) =
        (2 * (m : ℝ) * gMean) * ∑ r : Fin m, rMean r by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_r]; ring
  have hcg : ∑ _r : Fin m, ∑ s : Fin m, 2 * cMean s * gMean = 2 * (m : ℝ) ^ 2 * gMean ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show ∑ s : Fin m, 2 * cMean s * gMean = (2 * gMean) * ∑ s : Fin m, cMean s by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_c]; ring
  rw [hr1, hc1, hg1, ha_r, ha_c, ha_g, hrc, hrg, hcg]; ring

private lemma submatrixCentered_isDoublyCentered {m : ℕ} (hm : 1 ≤ m)
    (aSub : Fin m → Fin m → ℝ) :
    IsDoublyCenteredMatrix (submatrixCentered aSub) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  constructor
  · intro r
    simp only [submatrixCentered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ s : Fin m, submatrixCMean aSub s = (m : ℝ) * submatrixGMean aSub := by
      simp only [submatrixCMean, submatrixGMean, ← Finset.mul_sum]
      rw [Finset.sum_comm]; field_simp [hm_pos.ne']
    have h2 : ∑ s : Fin m, aSub r s = (m : ℝ) * submatrixRMean aSub r := by
      simp only [submatrixRMean]; field_simp [hm_pos.ne']
    rw [h1, h2]; ring
  · intro s
    simp only [submatrixCentered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ r : Fin m, submatrixRMean aSub r = (m : ℝ) * submatrixGMean aSub := by
      simp only [submatrixRMean, submatrixGMean, ← Finset.mul_sum]; field_simp [hm_pos.ne']
    have h2 : ∑ r : Fin m, aSub r s = (m : ℝ) * submatrixCMean aSub s := by
      simp only [submatrixCMean]; field_simp [hm_pos.ne']
    rw [h1, h2]; ring

private lemma submatrix_row_sum {n m : ℕ} {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    {i k p j : Fin n} (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (r : Fin m) :
    ∑ s : Fin m, submatrixA a eU eV r s = -(a (eU r).val p + a (eU r).val j) := by
  change ∑ s : Fin m, a (eU r).val (eV s).val = _
  rw [sum_equiv_erase2 eV (fun y ↦ a (eU r).val y), erase2,
    Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hpj.symm, Finset.mem_univ j⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ p), ha.1 (eU r).val]; ring

private lemma submatrix_col_sum {n m : ℕ} {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    {i k p j : Fin n} (hik : i ≠ k)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (s : Fin m) :
    ∑ r : Fin m, submatrixA a eU eV r s = -(a i (eV s).val + a k (eV s).val) := by
  change ∑ r : Fin m, a (eU r).val (eV s).val = _
  rw [sum_equiv_erase2 eU (fun x ↦ a x (eV s).val), erase2,
    Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 (eV s).val]; ring

private lemma submatrix_grand_sum {n m : ℕ} {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) :
    ∑ r : Fin m, ∑ s : Fin m, submatrixA a eU eV r s = a i p + a i j + a k p + a k j := by
  simp_rw [submatrix_row_sum ha hpj eU eV, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  rw [sum_equiv_erase2 eU (fun x ↦ a x p), sum_equiv_erase2 eU (fun x ↦ a x j), erase2,
    Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 p,
    Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
    Finset.sum_erase_eq_sub (Finset.mem_univ i), ha.2 j]; ring

private lemma submatrix_W_lift_eq {n m : ℕ} (hm : 1 ≤ m) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin m ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin m ≃ {y : Fin n // y ∈ erase2 p j}) (σ : Equiv.Perm (Fin m)) :
    permLinearStat a (submatrixLift hik hpj eU eV σ) - a i p - a k j =
      permLinearStat (submatrixCentered (submatrixA a eU eV)) σ +
        (a i p + a i j + a k p + a k j) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hgSum := submatrix_grand_sum ha hik hpj eU eV
  have hsplit : permLinearStat a (submatrixLift hik hpj eU eV σ) - a i p - a k j =
      ∑ r : Fin m, submatrixA a eU eV r (σ r) := by
    rw [permLinearStat_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩),
      submatrixLift_i, submatrixLift_k]
    have hU_sum : ∑ x ∈ erase2 i k, a x (submatrixLift hik hpj eU eV σ x) =
        ∑ r : Fin m, submatrixA a eU eV r (σ r) := by
      rw [← sum_equiv_erase2 eU (fun x ↦ a x (submatrixLift hik hpj eU eV σ x))]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [submatrixLift_U]; rfl
    change (a i p + (a k j + ∑ x ∈ erase2 i k, a x (submatrixLift hik hpj eU eV σ x))) -
      a i p - a k j = _
    rw [hU_sum]; ring
  rw [hsplit, permLinearStat_apply]
  simp only [submatrixCentered, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr1 : ∑ r : Fin m, submatrixRMean (submatrixA a eU eV) r =
      (a i p + a i j + a k p + a k j) / (m : ℝ) := by
    simp only [submatrixRMean, ← Finset.mul_sum, hgSum]; field_simp [hm_pos.ne']
  have hc1 : ∑ r : Fin m, submatrixCMean (submatrixA a eU eV) (σ r) =
      (a i p + a i j + a k p + a k j) / (m : ℝ) := by
    rw [Fintype.sum_equiv σ (fun r ↦ submatrixCMean (submatrixA a eU eV) (σ r))
      (submatrixCMean (submatrixA a eU eV)) (fun _ ↦ rfl)]
    simp only [submatrixCMean, ← Finset.mul_sum]; rw [Finset.sum_comm, hgSum]
    field_simp [hm_pos.ne']
  have hg1 : (m : ℝ) * submatrixGMean (submatrixA a eU eV) =
      (a i p + a i j + a k p + a k j) / (m : ℝ) := by
    simp only [submatrixGMean, hgSum]; field_simp [hm_pos.ne']
  rw [hr1, hc1, hg1]; ring

private lemma submatrix_row_col_sq_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → Fin n → ℝ}
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451) :
    (∀ r : Fin n, ∑ s : Fin n, a r s ^ 2 ≤ (n : ℝ) / 58) ∧
    (∀ s : Fin n, ∑ r : Fin n, a r s ^ 2 ≤ (n : ℝ) / 58) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hΛ_le : Λ ≤ (n : ℝ) / 451 := by have := (div_le_iff₀ hn_pos).mp hγ; linarith
  have hcube_bound : (n : ℝ) * Λ ^ 2 ≤ ((n : ℝ) / 58) ^ 3 := by
    calc (n : ℝ) * Λ ^ 2
        ≤ (n : ℝ) * ((n : ℝ) / 451) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ_nn hΛ_le 2) hn_pos.le
      _ = (n : ℝ) ^ 3 / 451 ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 3 / 58 ^ 3 := by
          gcongr; norm_num
      _ = ((n : ℝ) / 58) ^ 3 := by ring
  constructor
  · intro r
    have h1 := sum_sq_pow_three_le_card_mul_sum_cube (Finset.univ : Finset (Fin n)) (a r)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ s : Fin n, |a r s| ^ 3 ≤ Λ :=
      Finset.single_le_sum (f := fun r' ↦ ∑ s : Fin n, |a r' s| ^ 3)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ r)
    have hcub : (∑ s : Fin n, a r s ^ 2) ^ 3 ≤ ((n : ℝ) / 58) ^ 3 :=
      (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ by positivity) h2 2) hn_pos.le)).trans hcube_bound
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]
  · intro s
    have h1 := sum_sq_pow_three_le_card_mul_sum_cube (Finset.univ : Finset (Fin n)) (fun r ↦ a r s)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h2 : ∑ r : Fin n, |a r s| ^ 3 ≤ Λ := by
      rw [show Λ = ∑ s' : Fin n, ∑ r : Fin n, |a r s'| ^ 3 from Finset.sum_comm]
      exact Finset.single_le_sum (f := fun s' ↦ ∑ r : Fin n, |a r s'| ^ 3)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ s)
    have hcub : (∑ r : Fin n, a r s ^ 2) ^ 3 ≤ ((n : ℝ) / 58) ^ 3 :=
      (h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ by positivity) h2 2) hn_pos.le)).trans hcube_bound
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)]

private lemma submatrix_SB_le {n : ℕ} (hn : 3 ≤ n) {a : Fin n → Fin n → ℝ}
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    {i k p j : Fin n}
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j}) :
    ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), submatrixCentered (submatrixA a eU eV) r s ^ 2 ≤
      (n : ℝ) - 1 := by
  let aSub := submatrixA a eU eV
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2)
  have hSB_eq := sum_submatrix_sq_identity (by omega : 1 ≤ n - 2) aSub
  have haSub_sq_eq : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), aSub r s ^ 2 =
      ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2 := by
    calc ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), a (eU r).val (eV s).val ^ 2
        = ∑ r : Fin (n - 2), ∑ y ∈ erase2 p j, a (eU r).val y ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ sum_equiv_erase2 eV (fun y ↦ a (eU r).val y ^ 2)
      _ = ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2 :=
          sum_equiv_erase2 eU (fun x ↦ ∑ y ∈ erase2 p j, a x y ^ 2)
  have hsub_le : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), aSub r s ^ 2 ≤ (n : ℝ) - 1 := by
    rw [haSub_sq_eq, ← hsq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _)
  have hcm : (((n - 2 : ℕ) : ℝ) ^ 2) * submatrixGMean aSub ^ 2 ≤
      ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2), submatrixRMean aSub r ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n - 2)))
      (fun _ ↦ (1 : ℝ)) (submatrixRMean aSub)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    rw [show ∑ r : Fin (n - 2), submatrixRMean aSub r =
        ((n - 2 : ℕ) : ℝ) * submatrixGMean aSub by
      simp only [submatrixRMean, submatrixGMean, ← Finset.mul_sum]
      field_simp [hm_pos.ne']] at hcs
    nlinarith
  have hcn : 0 ≤ ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2), submatrixCMean aSub s ^ 2 :=
    mul_nonneg hm_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma submatrix_SB_ge {n : ℕ} (hn : 1000 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451)
    {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j}) :
    (92 / 100 : ℝ) * (((n - 2 : ℕ) : ℝ) - 1) ≤
      ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), submatrixCentered (submatrixA a eU eV) r s ^ 2 := by
  let aSub := submatrixA a eU eV
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by rw [hm_cast]; linarith
  obtain ⟨hrow_sq_le, hcol_sq_le⟩ := submatrix_row_col_sq_le (by omega) hγ
  have hSB_eq := sum_submatrix_sq_identity (by omega : 1 ≤ n - 2) aSub
  have haSub_sq_eq : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), aSub r s ^ 2 =
      ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2 := by
    calc ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), a (eU r).val (eV s).val ^ 2
        = ∑ r : Fin (n - 2), ∑ y ∈ erase2 p j, a (eU r).val y ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ sum_equiv_erase2 eV (fun y ↦ a (eU r).val y ^ 2)
      _ = ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2 :=
          sum_equiv_erase2 eU (fun x ↦ ∑ y ∈ erase2 p j, a x y ^ 2)
  have hsub_ge : (n : ℝ) - 1 - 4 * ((n : ℝ) / 58) ≤
      ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), aSub r s ^ 2 := by
    rw [haSub_sq_eq]
    have h1 : (n : ℝ) - 1 = (∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2) +
        (∑ x ∈ erase2 i k, (a x p ^ 2 + a x j ^ 2)) +
        ((∑ y : Fin n, a i y ^ 2) + ∑ y : Fin n, a k y ^ 2) := by
      rw [← hsq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩)]
      have hU_split : ∑ x ∈ erase2 i k, ∑ y : Fin n, a x y ^ 2 =
          (∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, a x y ^ 2) +
            ∑ x ∈ erase2 i k, (a x p ^ 2 + a x j ^ 2) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
          ← Finset.add_sum_erase (Finset.univ.erase p) _
            (Finset.mem_erase.mpr ⟨hpj.symm, Finset.mem_univ j⟩), erase2]; ring
      change _ = _; rw [← erase2, hU_split]; ring
    have h2 : ∑ x ∈ erase2 i k, (a x p ^ 2 + a x j ^ 2) ≤
        (∑ x : Fin n, a x p ^ 2) + ∑ x : Fin n, a x j ^ 2 := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _)
        (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _)
    linarith [hrow_sq_le i, hrow_sq_le k, hcol_sq_le p, hcol_sq_le j]
  have hr_bd : ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2), submatrixRMean aSub r ^ 2 ≤
      4 * ((n : ℝ) / 58) / ((n - 2 : ℕ) : ℝ) := by
    have hpt (r : Fin (n - 2)) : submatrixRMean aSub r ^ 2 ≤
        2 * (a (eU r).val p ^ 2 + a (eU r).val j ^ 2) / ((n - 2 : ℕ) : ℝ) ^ 2 := by
      simp only [submatrixRMean, aSub, submatrix_row_sum ha hpj eU eV]
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a (eU r).val p - a (eU r).val j)])
        (sq_nonneg _)
    have hcol_sum : ∑ r : Fin (n - 2), (a (eU r).val p ^ 2 + a (eU r).val j ^ 2) ≤
        2 * ((n : ℝ) / 58) := by
      rw [Finset.sum_add_distrib, sum_equiv_erase2 eU (fun x ↦ a x p ^ 2),
        sum_equiv_erase2 eU (fun x ↦ a x j ^ 2)]
      have hp_le : ∑ x ∈ erase2 i k, a x p ^ 2 ≤ ∑ x : Fin n, a x p ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _
      have hj_le : ∑ x ∈ erase2 i k, a x j ^ 2 ≤ ∑ x : Fin n, a x j ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _
      linarith [hp_le.trans (hcol_sq_le p), hj_le.trans (hcol_sq_le j)]
    calc ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2), submatrixRMean aSub r ^ 2
        ≤ ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2),
            (2 * (a (eU r).val p ^ 2 + a (eU r).val j ^ 2) / ((n - 2 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hpt r) hm_pos.le
      _ = (2 / ((n - 2 : ℕ) : ℝ)) * ∑ r : Fin (n - 2), (a (eU r).val p ^ 2 +
          a (eU r).val j ^ 2) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hm_pos.ne']
      _ ≤ (2 / ((n - 2 : ℕ) : ℝ)) * (2 * ((n : ℝ) / 58)) :=
          mul_le_mul_of_nonneg_left hcol_sum (by positivity)
      _ = 4 * ((n : ℝ) / 58) / ((n - 2 : ℕ) : ℝ) := by ring
  have hc_bd : ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2), submatrixCMean aSub s ^ 2 ≤
      4 * ((n : ℝ) / 58) / ((n - 2 : ℕ) : ℝ) := by
    have hpt (s : Fin (n - 2)) : submatrixCMean aSub s ^ 2 ≤
        2 * (a i (eV s).val ^ 2 + a k (eV s).val ^ 2) / ((n - 2 : ℕ) : ℝ) ^ 2 := by
      simp only [submatrixCMean, aSub, submatrix_col_sum ha hik eU eV]
      rw [mul_pow, one_div, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (a i (eV s).val - a k (eV s).val)])
        (sq_nonneg _)
    have hrow_sum : ∑ s : Fin (n - 2), (a i (eV s).val ^ 2 + a k (eV s).val ^ 2) ≤
        2 * ((n : ℝ) / 58) := by
      rw [Finset.sum_add_distrib, sum_equiv_erase2 eV (fun y ↦ a i y ^ 2),
        sum_equiv_erase2 eV (fun y ↦ a k y ^ 2)]
      have hi_le : ∑ y ∈ erase2 p j, a i y ^ 2 ≤ ∑ y : Fin n, a i y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _
      have hk_le : ∑ y ∈ erase2 p j, a k y ^ 2 ≤ ∑ y : Fin n, a k y ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ sq_nonneg _
      linarith [hi_le.trans (hrow_sq_le i), hk_le.trans (hrow_sq_le k)]
    calc ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2), submatrixCMean aSub s ^ 2
        ≤ ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2),
            (2 * (a i (eV s).val ^ 2 + a k (eV s).val ^ 2) / ((n - 2 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hpt s) hm_pos.le
      _ = (2 / ((n - 2 : ℕ) : ℝ)) * ∑ s : Fin (n - 2), (a i (eV s).val ^ 2 +
          a k (eV s).val ^ 2) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hm_pos.ne']
      _ ≤ (2 / ((n - 2 : ℕ) : ℝ)) * (2 * ((n : ℝ) / 58)) :=
          mul_le_mul_of_nonneg_left hrow_sum (by positivity)
      _ = 4 * ((n : ℝ) / 58) / ((n - 2 : ℕ) : ℝ) := by ring
  have hdiv_le : 4 * ((n : ℝ) / 58) / ((n - 2 : ℕ) : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ hm_pos, hm_cast]; linarith
  have hg_nn : 0 ≤ ((n - 2 : ℕ) : ℝ) ^ 2 * submatrixGMean aSub ^ 2 := by positivity
  have hr_le : ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2), submatrixRMean aSub r ^ 2 ≤ 1 / 10 :=
    hr_bd.trans hdiv_le
  have hc_le : ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2), submatrixCMean aSub s ^ 2 ≤ 1 / 10 :=
    hc_bd.trans hdiv_le
  change _ ≤ ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), submatrixCentered aSub r s ^ 2
  rw [hSB_eq, hm_cast]
  rw [hm_cast] at hg_nn hr_le hc_le
  linarith

private lemma cube_add_weighted_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ 3 ≤ (121 / 100 : ℝ) * u ^ 3 + 121 * v ^ 3 := by
  have h := mul_nonneg (sq_nonneg (u - 10 * v)) (show 0 ≤ 21 * u + 120 * v by linarith)
  linarith

private lemma cube_three_add_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x + y + z) ^ 3 ≤ 9 * (x ^ 3 + y ^ 3 + z ^ 3) := by
  have h1 := mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))
  have h2 := mul_nonneg (add_nonneg hy hz) (sq_nonneg (y - z))
  have h3 := mul_nonneg (add_nonneg hz hx) (sq_nonneg (z - x))
  have h4 := mul_nonneg (by linarith : 0 ≤ x + y + z)
    (show 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 by positivity)
  linarith

private lemma submatrix_ΛB_le {n : ℕ} (hn : 1000 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j}) :
    ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |submatrixCentered (submatrixA a eU eV) r s| ^ 3 ≤
      (5 / 4 : ℝ) * ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3 := by
  let aSub := submatrixA a eU eV
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hm998 : (998 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    have : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hm_cast]; linarith
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by linarith
  have htwo3 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  have hpt (r s : Fin (n - 2)) : |submatrixCentered aSub r s| ^ 3 ≤
      (121 / 100 : ℝ) * |aSub r s| ^ 3 +
        1089 * (|submatrixRMean aSub r| ^ 3 + |submatrixCMean aSub s| ^ 3 +
          |submatrixGMean aSub| ^ 3) := by
    have habs : |submatrixCentered aSub r s| ≤
        |aSub r s| + (|submatrixRMean aSub r| + |submatrixCMean aSub s| +
          |submatrixGMean aSub|) := by
      simp only [submatrixCentered]
      linarith [abs_add_le (aSub r s - submatrixRMean aSub r - submatrixCMean aSub s)
          (submatrixGMean aSub),
        abs_sub (aSub r s - submatrixRMean aSub r) (submatrixCMean aSub s),
        abs_sub (aSub r s) (submatrixRMean aSub r)]
    calc |submatrixCentered aSub r s| ^ 3
        ≤ (|aSub r s| + (|submatrixRMean aSub r| + |submatrixCMean aSub s| +
            |submatrixGMean aSub|)) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ ≤ (121 / 100 : ℝ) * |aSub r s| ^ 3 +
            121 * (|submatrixRMean aSub r| + |submatrixCMean aSub s| +
              |submatrixGMean aSub|) ^ 3 :=
          cube_add_weighted_le (abs_nonneg _) (by positivity)
      _ ≤ (121 / 100 : ℝ) * |aSub r s| ^ 3 +
            1089 * (|submatrixRMean aSub r| ^ 3 + |submatrixCMean aSub s| ^ 3 +
              |submatrixGMean aSub| ^ 3) := by
          linarith [cube_three_add_le (abs_nonneg (submatrixRMean aSub r))
            (abs_nonneg (submatrixCMean aSub s)) (abs_nonneg (submatrixGMean aSub))]
  have hS0 : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |aSub r s| ^ 3 ≤ Λ := by
    have heq : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |aSub r s| ^ 3 =
        ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, |a x y| ^ 3 := by
      calc ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |a (eU r).val (eV s).val| ^ 3
          = ∑ r : Fin (n - 2), ∑ y ∈ erase2 p j, |a (eU r).val y| ^ 3 :=
            Finset.sum_congr rfl fun r _ ↦ sum_equiv_erase2 eV (fun y ↦ |a (eU r).val y| ^ 3)
        _ = ∑ x ∈ erase2 i k, ∑ y ∈ erase2 p j, |a x y| ^ 3 :=
            sum_equiv_erase2 eU (fun x ↦ ∑ y ∈ erase2 p j, |a x y| ^ 3)
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity)
  have hSr : ∑ r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixRMean aSub r| ^ 3 ≤
      (8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ := by
    have h1 (r : Fin (n - 2)) : |submatrixRMean aSub r| ^ 3 ≤
        4 * (|a (eU r).val p| ^ 3 + |a (eU r).val j| ^ 3) / ((n - 2 : ℕ) : ℝ) ^ 3 := by
      simp only [submatrixRMean, aSub, submatrix_row_sum ha hpj eU eV]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos), mul_pow, one_div, inv_pow,
        ← div_eq_inv_mul, abs_neg]
      exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans
        (htwo3 _ _ (abs_nonneg _) (abs_nonneg _))) (by positivity)
    have hcol3 (s : Fin n) : ∑ x ∈ erase2 i k, |a x s| ^ 3 ≤ Λ :=
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans
        (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity).trans (by
        rw [show Λ = ∑ s' : Fin n, ∑ x : Fin n, |a x s'| ^ 3 from Finset.sum_comm]
        exact Finset.single_le_sum (f := fun s' ↦ ∑ x : Fin n, |a x s'| ^ 3)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ s))
    calc ∑ r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixRMean aSub r| ^ 3
        = ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2), |submatrixRMean aSub r| ^ 3 := by
          simp [Finset.mul_sum]
      _ ≤ ((n - 2 : ℕ) : ℝ) * ∑ r : Fin (n - 2),
            (4 * (|a (eU r).val p| ^ 3 + |a (eU r).val j| ^ 3) / ((n - 2 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ h1 r) hm_pos.le
      _ = (4 / ((n - 2 : ℕ) : ℝ) ^ 2) *
            ∑ r : Fin (n - 2), (|a (eU r).val p| ^ 3 + |a (eU r).val j| ^ 3) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hm_pos.ne']
      _ ≤ (4 / ((n - 2 : ℕ) : ℝ) ^ 2) * (2 * Λ) := mul_le_mul_of_nonneg_left (by
          rw [Finset.sum_add_distrib, sum_equiv_erase2 eU (fun x ↦ |a x p| ^ 3),
            sum_equiv_erase2 eU (fun x ↦ |a x j| ^ 3)]
          linarith [hcol3 p, hcol3 j]) (by positivity)
      _ = (8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ := by ring
  have hSc : ∑ _r : Fin (n - 2), ∑ s : Fin (n - 2), |submatrixCMean aSub s| ^ 3 ≤
      (8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ := by
    have h1 (s : Fin (n - 2)) : |submatrixCMean aSub s| ^ 3 ≤
        4 * (|a i (eV s).val| ^ 3 + |a k (eV s).val| ^ 3) / ((n - 2 : ℕ) : ℝ) ^ 3 := by
      simp only [submatrixCMean, aSub, submatrix_col_sum ha hik eU eV]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hm_pos), mul_pow, one_div, inv_pow,
        ← div_eq_inv_mul, abs_neg]
      exact div_le_div_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg _) (abs_add_le _ _) 3).trans
        (htwo3 _ _ (abs_nonneg _) (abs_nonneg _))) (by positivity)
    have hrow3 (r : Fin n) : ∑ y ∈ erase2 p j, |a r y| ^ 3 ≤ Λ :=
      (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.erase_subset _ _).trans
        (Finset.erase_subset _ _)) fun _ _ _ ↦ by positivity).trans
        (Finset.single_le_sum (f := fun r' ↦ ∑ y : Fin n, |a r' y| ^ 3)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ r))
    calc ∑ _r : Fin (n - 2), ∑ s : Fin (n - 2), |submatrixCMean aSub s| ^ 3
        = ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2), |submatrixCMean aSub s| ^ 3 := by simp
      _ ≤ ((n - 2 : ℕ) : ℝ) * ∑ s : Fin (n - 2),
            (4 * (|a i (eV s).val| ^ 3 + |a k (eV s).val| ^ 3) / ((n - 2 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ h1 s) hm_pos.le
      _ = (4 / ((n - 2 : ℕ) : ℝ) ^ 2) *
            ∑ s : Fin (n - 2), (|a i (eV s).val| ^ 3 + |a k (eV s).val| ^ 3) := by
          rw [← Finset.sum_div, ← Finset.mul_sum]; field_simp [hm_pos.ne']
      _ ≤ (4 / ((n - 2 : ℕ) : ℝ) ^ 2) * (2 * Λ) := mul_le_mul_of_nonneg_left (by
          rw [Finset.sum_add_distrib, sum_equiv_erase2 eV (fun y ↦ |a i y| ^ 3),
            sum_equiv_erase2 eV (fun y ↦ |a k y| ^ 3)]
          linarith [hrow3 i, hrow3 k]) (by positivity)
      _ = (8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ := by ring
  have hSg : ∑ _r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixGMean aSub| ^ 3 ≤
      (64 / ((n - 2 : ℕ) : ℝ) ^ 4) * Λ := by
    have habs : |a i p + a i j + a k p + a k j| ≤ |a i p| + |a i j| + |a k p| + |a k j| := by
      linarith [abs_add_le (a i p + a i j + a k p) (a k j), abs_add_le (a i p + a i j) (a k p),
        abs_add_le (a i p) (a i j)]
    have h4sum : (|a i p| + |a i j| + |a k p| + |a k j|) ^ 3 ≤
        16 * (|a i p| ^ 3 + |a i j| ^ 3 + |a k p| ^ 3 + |a k j| ^ 3) := by
      nlinarith [htwo3 |a i p| |a i j| (abs_nonneg _) (abs_nonneg _),
        htwo3 |a k p| |a k j| (abs_nonneg _) (abs_nonneg _),
        htwo3 (|a i p| + |a i j|) (|a k p| + |a k j|) (by positivity) (by positivity)]
    have hpt_le (r s : Fin n) : |a r s| ^ 3 ≤ Λ :=
      (Finset.single_le_sum (f := fun s' ↦ |a r s'| ^ 3) (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)).trans (Finset.single_le_sum
          (f := fun r' ↦ ∑ s' : Fin n, |a r' s'| ^ 3)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ r))
    have hg3 : |submatrixGMean aSub| ^ 3 ≤ 64 * Λ / ((n - 2 : ℕ) : ℝ) ^ 6 := by
      simp only [submatrixGMean, aSub, submatrix_grand_sum ha hik hpj eU eV]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hm_pos)), mul_pow, one_div, inv_pow,
        ← div_eq_inv_mul, show (((n - 2 : ℕ) : ℝ) ^ 2) ^ 3 = ((n - 2 : ℕ) : ℝ) ^ 6 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := (pow_le_pow_left₀ (abs_nonneg _) habs 3).trans h4sum
      linarith [hpt_le i p, hpt_le i j, hpt_le k p, hpt_le k j]
    calc ∑ _r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixGMean aSub| ^ 3
        = ((n - 2 : ℕ) : ℝ) ^ 2 * |submatrixGMean aSub| ^ 3 := by simp; ring
      _ ≤ ((n - 2 : ℕ) : ℝ) ^ 2 * (64 * Λ / ((n - 2 : ℕ) : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left hg3 (sq_nonneg _)
      _ = (64 / ((n - 2 : ℕ) : ℝ) ^ 4) * Λ := by field_simp [hm_pos.ne']
  have hsmall : 1089 * (8 / ((n - 2 : ℕ) : ℝ) ^ 2 + 8 / ((n - 2 : ℕ) : ℝ) ^ 2 +
      64 / ((n - 2 : ℕ) : ℝ) ^ 4) ≤ 4 / 100 := by
    have ha' : 8 / ((n - 2 : ℕ) : ℝ) ^ 2 ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hm_pos) (by positivity)]; nlinarith
    have hb' : 64 / ((n - 2 : ℕ) : ℝ) ^ 4 ≤ 1 / 100000 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 4) (by positivity)]
      have hm2 : (900000 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hm4 : (900000 : ℝ) ^ 2 ≤ (((n - 2 : ℕ) : ℝ) ^ 2) ^ 2 := by nlinarith
      linarith [show (((n - 2 : ℕ) : ℝ) ^ 2) ^ 2 = ((n - 2 : ℕ) : ℝ) ^ 4 by ring]
    linarith
  calc ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |submatrixCentered aSub r s| ^ 3
      ≤ ∑ r : Fin (n - 2), ∑ s : Fin (n - 2),
          ((121 / 100 : ℝ) * |aSub r s| ^ 3 +
            1089 * (|submatrixRMean aSub r| ^ 3 + |submatrixCMean aSub s| ^ 3 +
              |submatrixGMean aSub| ^ 3)) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hpt r s
    _ = (121 / 100 : ℝ) * (∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |aSub r s| ^ 3) +
          1089 * ((∑ r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixRMean aSub r| ^ 3) +
            (∑ _r : Fin (n - 2), ∑ s : Fin (n - 2), |submatrixCMean aSub s| ^ 3) +
            (∑ _r : Fin (n - 2), ∑ _s : Fin (n - 2), |submatrixGMean aSub| ^ 3)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (121 / 100 : ℝ) * Λ +
          1089 * ((8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ + (8 / ((n - 2 : ℕ) : ℝ) ^ 2) * Λ +
            (64 / ((n - 2 : ℕ) : ℝ) ^ 4) * Λ) := by linarith
    _ = (121 / 100 + 1089 * (8 / ((n - 2 : ℕ) : ℝ) ^ 2 + 8 / ((n - 2 : ℕ) : ℝ) ^ 2 +
          64 / ((n - 2 : ℕ) : ℝ) ^ 4)) * Λ := by ring
    _ ≤ (5 / 4 : ℝ) * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ_nn

private lemma cond_submatrix_L1_le {n : ℕ} (hn : 1000 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    [MeasurableSpace (Equiv.Perm (Fin (n - 2)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (n - 2)))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j}) :
    (∫ π, (if π i = p ∧ π k = j then |permLinearStat a π - a i p - a k j| else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 + (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|)) := by
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by rw [hm_cast]; linarith
  have hm1_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) - 1 := by rw [hm_cast]; linarith
  let b := submatrixCentered (submatrixA a eU eV)
  let μB : ℝ := (a i p + a i j + a k p + a k j) / ((n - 2 : ℕ) : ℝ)
  rw [integral_cond_submatrix_eq (by omega) hik hpj eU eV]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp_rw [submatrix_W_lift_eq (by omega) ha hik hpj eU eV]
  have hSB_le := submatrix_SB_le (by omega) hsq eU eV
  have hWB2 : ∫ σ, permLinearStat b σ ^ 2 ∂Equiv.Perm.uniformMeasure (Fin (n - 2)) ≤ 2 := by
    rw [integral_permLinearStat_sq (by omega) (submatrixCentered_isDoublyCentered (by omega) _),
      div_le_iff₀ hm1_pos]
    change ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), b r s ^ 2 ≤ _
    rw [hm_cast]; linarith
  have hWB1 : ∫ σ, |permLinearStat b σ| ∂Equiv.Perm.uniformMeasure (Fin (n - 2)) ≤ 2 := by
    calc ∫ σ, |permLinearStat b σ| ∂Equiv.Perm.uniformMeasure (Fin (n - 2))
        ≤ ∫ σ, ((1 + permLinearStat b σ ^ 2) / 2) ∂Equiv.Perm.uniformMeasure (Fin (n - 2)) :=
          integral_mono (Equiv.Perm.integrable_uniformMeasure _)
            (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ by
              have := sq_abs (permLinearStat b σ)
              nlinarith [sq_nonneg (|permLinearStat b σ| - 1)]
      _ = (1 + ∫ σ, permLinearStat b σ ^ 2 ∂Equiv.Perm.uniformMeasure (Fin (n - 2))) / 2 := by
          rw [integral_div, integral_add (integrable_const 1)
            (Equiv.Perm.integrable_uniformMeasure _), integral_const, probReal_univ, one_smul]
      _ ≤ 2 := by linarith
  have hμB : |μB| ≤ (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|) := by
    simp only [μB]; rw [abs_div, abs_of_pos hm_pos, hm_cast, one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    linarith [abs_add_le (a i p + a i j + a k p) (a k j), abs_add_le (a i p + a i j) (a k p),
      abs_add_le (a i p) (a i j)]
  calc ∫ σ, |permLinearStat b σ + μB| ∂Equiv.Perm.uniformMeasure (Fin (n - 2))
      ≤ ∫ σ, (|permLinearStat b σ| + |μB|) ∂Equiv.Perm.uniformMeasure (Fin (n - 2)) :=
        integral_mono (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _) fun _ ↦ abs_add_le _ _
    _ = (∫ σ, |permLinearStat b σ| ∂Equiv.Perm.uniformMeasure (Fin (n - 2))) + |μB| := by
        rw [integral_add (Equiv.Perm.integrable_uniformMeasure _) (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 + (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|) := by linarith

private lemma cond_submatrix_conc_le {n : ℕ} (hn : 1000 ≤ n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    [MeasurableSpace (Equiv.Perm (Fin (n - 2)))]
    [MeasurableSingletonClass (Equiv.Perm (Fin (n - 2)))]
    {a : Fin n → Fin n → ℝ} (ha : IsDoublyCenteredMatrix a)
    (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451)
    {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j)
    (eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k})
    (eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j})
    (u : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (Equiv.Perm.uniformMeasure (Fin n)).real
        {π | π i = p ∧ π k = j ∧ u ≤ permLinearStat a π ∧ permLinearStat a π ≤ u + t} ≤
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        ((20 / 19 : ℝ) * t + 74 * ((∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3) / (n : ℝ))) := by
  set Λ : ℝ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
  have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hm_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  have hm_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by rw [hm_cast]; linarith
  have hm1_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) - 1 := by rw [hm_cast]; linarith
  let b := submatrixCentered (submatrixA a eU eV)
  let μB : ℝ := (a i p + a i j + a k p + a k j) / ((n - 2 : ℕ) : ℝ)
  set SB : ℝ := ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), b r s ^ 2
  have hSB_ge : (92 / 100 : ℝ) * (((n - 2 : ℕ) : ℝ) - 1) ≤ SB :=
    submatrix_SB_ge hn ha hsq hγ hik hpj eU eV
  have hΛB_le : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |b r s| ^ 3 ≤ (5 / 4 : ℝ) * Λ :=
    submatrix_ΛB_le hn ha hik hpj eU eV
  set σB : ℝ := Real.sqrt (SB / (((n - 2 : ℕ) : ℝ) - 1))
  have hσB_ge : (19 / 20 : ℝ) ≤ σB := by
    rw [show (19 / 20 : ℝ) = Real.sqrt (361 / 400) by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 19 / 20)]; norm_num]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hm1_pos).mpr (by linarith))
  have hσB_pos : 0 < σB := by linarith
  let bNorm (r s : Fin (n - 2)) : ℝ := σB⁻¹ * b r s
  have hbNorm_dc : IsDoublyCenteredMatrix bNorm :=
    (submatrixCentered_isDoublyCentered (by omega) _).const_mul σB⁻¹
  have hbNorm_sq : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), bNorm r s ^ 2 =
      ((n - 2 : ℕ) : ℝ) - 1 := by
    simp only [bNorm, mul_pow, ← Finset.mul_sum]
    have hσ2 : σB ^ 2 = SB / (((n - 2 : ℕ) : ℝ) - 1) :=
      Real.sq_sqrt (div_nonneg (by linarith) hm1_pos.le)
    rw [inv_pow, hσ2, inv_div]; change _ * SB = _
    field_simp [hm1_pos.ne', (by linarith : SB ≠ 0)]
  have hconc := permLinearStat_concentration_le (by omega : 2 ≤ n - 2) hbNorm_dc hbNorm_sq
    (σB⁻¹ * (u - a i p - a k j - μB)) (mul_nonneg (inv_nonneg.mpr hσB_pos.le) ht)
  let S_int : Set (Equiv.Perm (Fin n)) :=
    {π | u ≤ permLinearStat a π ∧ permLinearStat a π ≤ u + t}
  let S_cond : Set (Equiv.Perm (Fin n)) :=
    {π | π i = p ∧ π k = j ∧ u ≤ permLinearStat a π ∧ permLinearStat a π ≤ u + t}
  let T_int : Set (Equiv.Perm (Fin (n - 2))) :=
    {σ | σB⁻¹ * (u - a i p - a k j - μB) ≤ permLinearStat bNorm σ ∧
      permLinearStat bNorm σ ≤ σB⁻¹ * (u - a i p - a k j - μB) + σB⁻¹ * t}
  have hmeas_eq : (Equiv.Perm.uniformMeasure (Fin n)).real S_cond =
      ∫ π, (if π i = p ∧ π k = j then S_int.indicator (fun _ ↦ (1 : ℝ)) π else 0)
        ∂Equiv.Perm.uniformMeasure (Fin n) := by
    have heq : (fun π : Equiv.Perm (Fin n) ↦
          if π i = p ∧ π k = j then S_int.indicator (fun _ ↦ (1 : ℝ)) π else 0) =
        S_cond.indicator (fun _ ↦ (1 : ℝ)) := by
      ext π
      by_cases h1 : π i = p ∧ π k = j
      · rw [ite_eq_left h1]
        by_cases h2 : π ∈ S_int
        · have hc : π ∈ S_cond := ⟨h1.1, h1.2, h2.1, h2.2⟩
          rw [Set.indicator_of_mem h2, Set.indicator_of_mem hc]
        · have hnc : π ∉ S_cond := fun hc ↦ h2 ⟨hc.2.2.1, hc.2.2.2⟩
          rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem hnc]
      · have hnc : π ∉ S_cond := fun hc ↦ h1 ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right h1, Set.indicator_of_notMem hnc]
    rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
  change (Equiv.Perm.uniformMeasure (Fin n)).real S_cond ≤ _
  rw [hmeas_eq, integral_cond_submatrix_eq (by omega) hik hpj eU eV]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmeas_m :
      (∫ σ, S_int.indicator (fun _ ↦ (1 : ℝ)) (submatrixLift hik hpj eU eV σ)
        ∂Equiv.Perm.uniformMeasure (Fin (n - 2))) =
      (Equiv.Perm.uniformMeasure (Fin (n - 2))).real T_int := by
    have heq : (fun σ : Equiv.Perm (Fin (n - 2)) ↦
          S_int.indicator (fun _ ↦ (1 : ℝ)) (submatrixLift hik hpj eU eV σ)) =
        T_int.indicator (fun _ ↦ (1 : ℝ)) := by
      ext σ
      have hiff : submatrixLift hik hpj eU eV σ ∈ S_int ↔ σ ∈ T_int := by
        have hW : permLinearStat a (submatrixLift hik hpj eU eV σ) =
            permLinearStat b σ + a i p + a k j + μB := by
          linarith [submatrix_W_lift_eq (by omega) ha hik hpj eU eV σ]
        have hbN : permLinearStat bNorm σ = σB⁻¹ * permLinearStat b σ :=
          permLinearStat_const_mul σB⁻¹ b σ
        change (u ≤ permLinearStat a (submatrixLift hik hpj eU eV σ) ∧
            permLinearStat a (submatrixLift hik hpj eU eV σ) ≤ u + t) ↔
          (σB⁻¹ * (u - a i p - a k j - μB) ≤ permLinearStat bNorm σ ∧
            permLinearStat bNorm σ ≤ σB⁻¹ * (u - a i p - a k j - μB) + σB⁻¹ * t)
        rw [hW, hbN, ← mul_add, mul_le_mul_iff_right₀ (inv_pos.mpr hσB_pos),
          mul_le_mul_iff_right₀ (inv_pos.mpr hσB_pos)]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases h : submatrixLift hik hpj eU eV σ ∈ S_int
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
    rw [heq, integral_indicator_const _ (Set.toFinite _).measurableSet, smul_eq_mul, mul_one]
  rw [hmeas_m]; refine hconc.trans ?_
  have hinv_le : σB⁻¹ ≤ (20 / 19 : ℝ) :=
    (inv_le_comm₀ hσB_pos (by positivity)).mpr (by linarith)
  have ht_bd : σB⁻¹ * t ≤ (20 / 19 : ℝ) * t := mul_le_mul_of_nonneg_right hinv_le ht
  have hΛ_bd : (50 / ((n - 2 : ℕ) : ℝ)) *
      ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |bNorm r s| ^ 3 ≤ 74 * (Λ / (n : ℝ)) := by
    have hnorm3 : ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |bNorm r s| ^ 3 =
        σB⁻¹ ^ 3 * ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |b r s| ^ 3 := by
      simp only [bNorm, abs_mul, abs_of_pos (inv_pos.mpr hσB_pos), mul_pow, ← Finset.mul_sum]
    rw [hnorm3]
    have hσ3 : σB⁻¹ ^ 3 ≤ (20 / 19 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
    have hm_ratio : 50 / ((n - 2 : ℕ) : ℝ) ≤ (50000 / 998 : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_pos, hm_cast]; linarith
    have hb3_nn : 0 ≤ ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |b r s| ^ 3 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (50 / ((n - 2 : ℕ) : ℝ)) *
            (σB⁻¹ ^ 3 * ∑ r : Fin (n - 2), ∑ s : Fin (n - 2), |b r s| ^ 3)
        ≤ ((50000 / 998 : ℝ) / (n : ℝ)) * ((20 / 19 : ℝ) ^ 3 * ((5 / 4 : ℝ) * Λ)) :=
          mul_le_mul hm_ratio (mul_le_mul hσ3 hΛB_le hb3_nn (by positivity))
            (by positivity) (by positivity)
      _ = ((50000 / 998 : ℝ) * (20 / 19 : ℝ) ^ 3 * (5 / 4 : ℝ)) * (Λ / (n : ℝ)) := by ring
      _ ≤ 74 * (Λ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hΛ_nn hn_pos.le)
  linarith

/-- **Submatrix Conditioning & Concentration Lemma**: for $n \ge 1000$, a normalized doubly
centered matrix $a$ with $\gamma = \Lambda / n \le 1 / 451$, distinct rows $i \neq k$, and
distinct columns $p \neq j$, conditioning a uniform random permutation $\pi$ on
$\pi(i) = p \wedge \pi(k) = j$ yields:
1. Conditional $L^1$ bound on the remainder sum $W_0(\pi) = \sum_{r \notin \{i, k\}} a_{r, \pi(r)}$.
2. Conditional interval concentration bound for any $u \in \mathbb{R}$ and $t \ge 0$. -/
theorem cond_submatrix_W_and_conc_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (hn : 1000 ≤ n) {a : Fin n → Fin n → ℝ}
    (ha : IsDoublyCenteredMatrix a) (hsq : ∑ i : Fin n, ∑ j : Fin n, a i j ^ 2 = (n : ℝ) - 1)
    (hγ : (∑ i : Fin n, ∑ j : Fin n, |a i j| ^ 3) / (n : ℝ) ≤ 1 / 451)
    {i k p j : Fin n} (hik : i ≠ k) (hpj : p ≠ j) :
    let Λ := ∑ r : Fin n, ∑ s : Fin n, |a r s| ^ 3
    (∫ π, (if π i = p ∧ π k = j then
        |permLinearStat a π - a i p - a k j| else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
      (1 / ((n : ℝ) * ((n : ℝ) - 1))) *
        (2 + (1 / ((n : ℝ) - 2)) * (|a i p| + |a i j| + |a k p| + |a k j|)) ∧
    (∀ (u : ℝ) {t : ℝ}, 0 ≤ t →
      (Equiv.Perm.uniformMeasure (Fin n)).real
          {π | π i = p ∧ π k = j ∧ u ≤ permLinearStat a π ∧ permLinearStat a π ≤ u + t} ≤
        (1 / ((n : ℝ) * ((n : ℝ) - 1))) * ((20 / 19 : ℝ) * t + 74 * (Λ / (n : ℝ)))) := by
  intro Λ
  let eU : Fin (n - 2) ≃ {x : Fin n // x ∈ erase2 i k} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (card_erase2_eq hik))).symm
  let eV : Fin (n - 2) ≃ {y : Fin n // y ∈ erase2 p j} :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (card_erase2_eq hpj))).symm
  let _ : MeasurableSpace (Equiv.Perm (Fin (n - 2))) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin (n - 2))) := ⟨fun _ ↦ trivial⟩
  exact ⟨cond_submatrix_L1_le hn ha hsq hik hpj eU eV,
    fun u {t} ht ↦ cond_submatrix_conc_le hn ha hsq hγ hik hpj eU eV u ht⟩

end SubmatrixConcentration

end ProbabilityTheory
