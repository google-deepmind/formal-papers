module

public import PaperLib.Dynamics.Torus.AntiPeriodic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Torus Linear Forms, Integer Vector Shells, Arithmetic Bounds, and Gallagher's Overlap Lemma

Reusable measure-theoretic, lattice-geometric, and arithmetic infrastructure for metric Diophantine
approximation on linear forms over `UnitAddTorus ι = (ℝ / ℤ)^ι`:

1. **Unit cube and torus quotient bridge**: `DiophantineApproximation.unitCube ι = [0, 1)^ι`,
   measurability, unit volume, probability restriction, and measure-preserving projection
   `DiophantineApproximation.toUnitAddTorus`.
2. **Integer max-norm, shells, and parallelism**: `Int.supNorm`, finite shells `Int.shellFinset`
   with cardinality and gcd-stratified 2D totient bounds, and `Int.AreParallel` via `Int.primVec`
   and $2 \times 2$ minors, with positive/negative `Fin 2` witnesses.
3. **Torus linear forms (Sprindžuk Chap. 1 Lemmas 8–9)**:
   `DiophantineApproximation.realLinearForm`, `DiophantineApproximation.torusLinearForm`, measure
   preservation for $q \neq 0$ and pairwise product measure preservation for non-parallel $q, r$,
   plus unit-cube compositions.
4. **Arithmetic bounds, lattice counting, and Gallagher's overlap lemma (`[Gal65, Lemma 1]`)**:
   Euler product lower bound, Dirichlet convolution identity for
   $\sum_{d \mid q} (\varphi(d)/d)\varphi(q/d)$, $\varphi(q)\sigma_1(q) \le q^2$ (strict at $q=6$),
   $\sum_{e=1}^d \gcd(d, e) \le d \tau(d)$, $\tau(n)/\varphi(n) \to 0$, open-interval and scaled
   open-box lattice counting, `DiophantineApproximation.openCube`, and Gallagher's overlap lemma
   (`ENNReal` and `volume.real` forms).

## Main declarations

- `DiophantineApproximation.unitCube`, `DiophantineApproximation.toUnitAddTorus`,
  `DiophantineApproximation.measurePreserving_toUnitAddTorus_unitCube`
- `Int.supNorm`, `Int.shellFinset`, `Int.card_shellFinset_le`, `Int.card_shellFinset_ge`,
  `Int.card_shellFinset_fin_two_vecGcd_eq_le`, `Int.AreParallel`,
  `Int.areParallel_iff_primVec_eq_or_neg`, `Int.exists_det_ne_zero_of_not_areParallel`
- `DiophantineApproximation.realLinearForm`, `DiophantineApproximation.torusLinearForm`,
  `DiophantineApproximation.measurePreserving_torusLinearForm`,
  `DiophantineApproximation.measurePreserving_prod_torusLinearForm` (Sprindžuk Chap. 1 Lemmas 8–9)
- `Nat.prod_primeFactors_one_sub_inv_sq_ge`, `Nat.sum_divisors_totient_div_mul_totient`,
  `Nat.totient_mul_sigma_le_sq`, `Nat.sum_gcd_le_mul_card_divisors`,
  `Nat.tendsto_card_divisors_div_totient`, `Int.card_int_mem_Ioo_sub_le`,
  `Int.card_lattice_mem_openBox_sub_le`, `DiophantineApproximation.openCube`,
  `DiophantineApproximation.tsum_volume_openCube_inter_add_int_le`,
  `DiophantineApproximation.tsum_volume_real_openCube_inter_add_int_le`

## References

* Seongmin Kim, *Inhomogeneous Khintchine-Groshev theorem without monotonicity*,
  arXiv:2411.07932 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal Topology

/-! ### Section 1: Unit Cube and Torus Quotient Bridge -/

namespace DiophantineApproximation

/-- The half-open unit cube $[0, 1)^\iota \subseteq \mathbb{R}^\iota$. -/
@[expose] def unitCube (ι : Type*) : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1

lemma unitCube_def (ι : Type*) : unitCube ι = Set.univ.pi fun _ ↦ Set.Ico (0 : ℝ) 1 := rfl

@[simp, grind =] lemma mem_unitCube {ι : Type*} {x : ι → ℝ} :
    x ∈ unitCube ι ↔ ∀ i, 0 ≤ x i ∧ x i < 1 := by simp [unitCube_def]

/-- The half-open unit cube `DiophantineApproximation.unitCube ι` is measurable for every
countable index type. -/
theorem measurableSet_unitCube {ι : Type*} [Countable ι] : MeasurableSet (unitCube ι) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

/-- The Lebesgue volume of `DiophantineApproximation.unitCube ι` equals `1` for every finite
index type `ι`. -/
theorem volume_unitCube (ι : Type*) [Fintype ι] : (volume : Measure (ι → ℝ)) (unitCube ι) = 1 := by
  rw [unitCube_def, MeasureTheory.volume_pi_pi]; simp

/-- Restricting Lebesgue measure on `ι → ℝ` to `DiophantineApproximation.unitCube ι` yields a
probability measure. -/
theorem isProbabilityMeasure_volume_restrict_unitCube (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure ((volume : Measure (ι → ℝ)).restrict (unitCube ι)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

/-- The coordinatewise quotient map `(ι → ℝ) → UnitAddTorus ι` reducing each coordinate mod `1`. -/
@[expose] def toUnitAddTorus (ι : Type*) (x : ι → ℝ) : UnitAddTorus ι :=
  fun p ↦ (x p : UnitAddCircle)

lemma toUnitAddTorus_def (ι : Type*) (x : ι → ℝ) :
    toUnitAddTorus ι x = fun p ↦ (x p : UnitAddCircle) := rfl

@[simp, grind =] lemma toUnitAddTorus_apply {ι : Type*} (x : ι → ℝ) (p : ι) :
    toUnitAddTorus ι x p = (x p : UnitAddCircle) := rfl

/-- The coordinatewise quotient projection `DiophantineApproximation.toUnitAddTorus ι` is
measurable. -/
@[fun_prop] theorem measurable_toUnitAddTorus (ι : Type*) : Measurable (toUnitAddTorus ι) :=
  measurable_pi_iff.mpr fun p ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply p)

/-- The quotient projection `DiophantineApproximation.toUnitAddTorus ι` pushes
`volume.restrict (unitCube ι)` forward to Haar `volume` on `UnitAddTorus ι`. -/
theorem measurePreserving_toUnitAddTorus_unitCube (ι : Type*) [Fintype ι] :
    MeasurePreserving (toUnitAddTorus ι)
      ((volume : Measure (ι → ℝ)).restrict (unitCube ι))
      (volume : Measure (UnitAddTorus ι)) := by
  have hrest : (volume : Measure (ι → ℝ)).restrict (unitCube ι) =
      Measure.pi fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
    exact congrArg Measure.pi (funext fun _ ↦ by
      rw [zero_add, Measure.restrict_congr_set Ico_ae_eq_Ioc])
  rw [hrest]
  exact measurePreserving_pi _ _ fun _ ↦ UnitAddCircle.measurePreserving_mk 0

end DiophantineApproximation

/-! ### Section 2: Integer Vector Max-Norm, Shells, and Parallelism -/

namespace Int

section SupNorm

variable {ι : Type*} [Fintype ι]

/-- The $\ell^\infty$ (supremum) norm of `q : ι → ℤ`, i.e., `max_i (q i).natAbs` (`0` if `ι` is
empty). -/
@[expose] def supNorm (q : ι → ℤ) : ℕ := Finset.univ.sup fun i ↦ (q i).natAbs

lemma supNorm_def (q : ι → ℤ) : supNorm q = Finset.univ.sup fun i ↦ (q i).natAbs := rfl

@[simp, grind =] lemma supNorm_zero : supNorm (0 : ι → ℤ) = 0 := by simp [supNorm_def]

@[simp] theorem supNorm_eq_zero_iff {q : ι → ℤ} : supNorm q = 0 ↔ q = 0 := by
  rw [supNorm_def]
  change (Finset.univ.sup fun i ↦ (q i).natAbs) = ⊥ ↔ q = 0
  rw [Finset.sup_eq_bot_iff, funext_iff]; simp

/-- Every nonzero integer vector has strictly positive supremum norm. -/
theorem supNorm_pos_of_ne_zero {q : ι → ℤ} (hq : q ≠ 0) : 0 < supNorm q :=
  Nat.pos_iff_ne_zero.mpr (mt supNorm_eq_zero_iff.mp hq)

/-- Every coordinate's absolute value is bounded above by `Int.supNorm q`. -/
theorem natAbs_le_supNorm (q : ι → ℤ) (i : ι) : (q i).natAbs ≤ supNorm q :=
  Finset.le_sup (f := fun j ↦ (q j).natAbs) (Finset.mem_univ i)

/-- On a nonempty finite index type, `Int.supNorm q` is attained at some coordinate. -/
theorem exists_natAbs_eq_supNorm [Nonempty ι] (q : ι → ℤ) : ∃ i : ι, (q i).natAbs = supNorm q :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (q i).natAbs)
  ⟨i, hi.symm⟩

@[simp] theorem supNorm_neg (q : ι → ℤ) : supNorm (-q) = supNorm q := by simp [supNorm_def]

/-- Integer scalar multiplication scales `Int.supNorm` by `c.natAbs`. -/
theorem supNorm_smul (c : ℤ) (q : ι → ℤ) : supNorm (c • q) = c.natAbs * supNorm q := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim q 0]; simp
  · refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · simpa only [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul] using
        Nat.mul_le_mul_left c.natAbs (natAbs_le_supNorm q i)
    · obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm q
      exact (show c.natAbs * supNorm q = ((c • q) i).natAbs by
        rw [← hi]; simp [Pi.smul_apply, Int.natAbs_mul]) ▸ natAbs_le_supNorm (c • q) i

/-- `Int.vecGcd q` divides `Int.supNorm q`. -/
theorem vecGcd_dvd_supNorm (q : ι → ℤ) : vecGcd q ∣ supNorm q := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Subsingleton.elim q 0]; simp
  · obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm q; exact hi ▸ vecGcd_dvd_natAbs q i

/-- Factorization `Int.supNorm q = Int.vecGcd q * Int.supNorm (Int.primVec q)`. -/
theorem supNorm_eq_vecGcd_mul_supNorm_primVec (q : ι → ℤ) :
    supNorm q = vecGcd q * supNorm (primVec q) := by
  conv_lhs => rw [← vecGcd_smul_primVec q]
  rw [supNorm_smul, Int.natAbs_natCast]

/-- On `Fin 1`, `Int.supNorm q` equals `(q 0).natAbs`. -/
theorem supNorm_fin_one (q : Fin 1 → ℤ) : supNorm q = (q 0).natAbs := by simp [supNorm_def]

end SupNorm

private lemma mem_Icc_of_natAbs_le {z : ℤ} {k : ℕ} (h : z.natAbs ≤ k) :
    z ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) :=
  Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h))

/-- The finite shell of integer vectors `q : ι → ℤ` having supremum norm equal to `k`. -/
@[expose] noncomputable def shellFinset (ι : Type*) [Fintype ι] (k : ℕ) : Finset (ι → ℤ) :=
  let _ := Classical.decEq ι
  (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun q ↦ supNorm q = k

lemma shellFinset_def (ι : Type*) [Fintype ι] (k : ℕ) :
    shellFinset ι k = let _ := Classical.decEq ι
      (Fintype.piFinset fun _ : ι ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter fun q ↦ supNorm q = k :=
  rfl

@[simp, grind =] theorem mem_shellFinset {ι : Type*} [Fintype ι] {q : ι → ℤ} {k : ℕ} :
    q ∈ shellFinset ι k ↔ supNorm q = k := by
  rw [shellFinset_def]; simp only [Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  exact fun hsup i ↦ mem_Icc_of_natAbs_le ((natAbs_le_supNorm q i).trans_eq hsup)

@[simp] theorem shellFinset_zero (ι : Type*) [Fintype ι] : shellFinset ι 0 = {0} := by ext q; simp

/-- Distinct max-norm shells `Int.shellFinset ι k` are pairwise disjoint. -/
theorem pairwise_disjoint_shellFinset (ι : Type*) [Fintype ι] :
    Pairwise (Disjoint on shellFinset ι) := fun _ _ hne ↦
  Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((mem_shellFinset.mp h1).symm.trans (mem_shellFinset.mp h2))

/-- Upper bound on the cardinality of the `k`-shell in `ℤ^n` for `n ≥ 1` and `k ≥ 1`:
`#(shellFinset (Fin n) k) ≤ 2 * n * 3^(n - 1) * k^(n - 1)`. -/
theorem card_shellFinset_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (shellFinset (Fin n) k).card ≤ 2 * n * 3 ^ (n - 1) * k ^ (n - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let box (i : Fin n) : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun j : Fin n ↦
      if j = i then ({(k : ℤ), -(k : ℤ)} : Finset ℤ) else Finset.Icc (-(k : ℤ)) (k : ℤ)
  have hsub : shellFinset (Fin n) k ⊆ Finset.univ.biUnion box := fun q hq ↦ by
    rw [mem_shellFinset] at hq
    obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm q
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji; simpa using Int.natAbs_eq_iff.mp (hi.trans hq)
    · simpa [hji] using mem_Icc_of_natAbs_le ((natAbs_le_supNorm q j).trans_eq hq)
  have hIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card ≤ 3 * k := by rw [Int.card_Icc]; omega
  have hbox_card (i : Fin n) : (box i).card ≤ 2 * 3 ^ (n - 1) * k ^ (n - 1) := by
    rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i, (if j = i then ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
        else Finset.Icc (-(k : ℤ)) (k : ℤ)).card) =
        (Finset.Icc (-(k : ℤ)) (k : ℤ)).card ^ (n - 1) := by
      rw [Finset.prod_congr rfl (g := fun _ ↦ (Finset.Icc (-(k : ℤ)) (k : ℤ)).card)
          fun j hj ↦ by simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte],
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
    simp only [↓reduceIte, hrest]
    exact (Nat.mul_le_mul Finset.card_le_two (Nat.pow_le_pow_left hIcc (n - 1))).trans_eq
      (by rw [mul_pow, mul_assoc])
  exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
    ((Finset.sum_le_sum fun i _ ↦ hbox_card i).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring))

/-- Lower bound on the cardinality of the `k`-shell in `ℤ^n` for `n ≥ 1` and all `k : ℕ`:
`k^(n - 1) ≤ #(shellFinset (Fin n) k)`. -/
theorem card_shellFinset_ge {n k : ℕ} (hn : 1 ≤ n) :
    k ^ (n - 1) ≤ (shellFinset (Fin n) k).card := by
  let f : (Fin (n - 1) → Fin k) → (Fin n → ℤ) := fun v i ↦
    if h : i.val = 0 then (k : ℤ) else ((v ⟨i.val - 1, by omega⟩ : ℕ) : ℤ)
  have hf_mem : ∀ v ∈ (Finset.univ : Finset (Fin (n - 1) → Fin k)),
      f v ∈ shellFinset (Fin n) k := fun v _ ↦ by
    rw [mem_shellFinset]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_)
      ((show (f v ⟨0, hn⟩).natAbs = k by simp [f]) ▸ natAbs_le_supNorm (f v) ⟨0, hn⟩)
    dsimp [f]; split_ifs with h
    · simp
    · simpa only [Int.natAbs_natCast] using le_of_lt (v ⟨i.val - 1, by omega⟩).isLt
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (n - 1) → Fin k)) := fun v₁ _ v₂ _ h ↦ by
    funext j
    have hj := congrFun h ⟨j.val + 1, by omega⟩
    simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel, Int.ofNat_inj] at hj
    exact Fin.ext hj
  simpa using Finset.card_le_card_of_injOn f hf_mem hf_inj

private lemma card_shellFinset_fin_two_prim_le {m : ℕ} (hm : 1 ≤ m) :
    ((shellFinset (Fin 2) m).filter fun u ↦ vecGcd u = 1).card ≤ 8 * m.totient := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsub : (shellFinset (Fin 2) 1).filter (fun u ↦ vecGcd u = 1) ⊆
        (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 1).erase 0 := fun u hu ↦ by
      have hsup : supNorm u = 1 := mem_shellFinset.mp (Finset.mem_filter.mp hu).1
      exact Finset.mem_erase.mpr ⟨fun h0 ↦ by simp [h0] at hsup,
        Fintype.mem_piFinset.mpr fun j ↦
          mem_Icc_of_natAbs_le ((natAbs_le_supNorm u j).trans_eq hsup)⟩
    have h0mem : (0 : Fin 2 → ℤ) ∈ Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 1 :=
      Fintype.mem_piFinset.mpr fun _ ↦ by simp
    have hcard_box :
        ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-1 : ℤ) 1).erase 0).card = 8 := by
      rw [Finset.card_erase_of_mem h0mem, Fintype.card_piFinset]; decide
    simpa [Nat.totient_one, hcard_box] using Finset.card_le_card hsub
  · let S := (shellFinset (Fin 2) m).filter fun u ↦ vecGcd u = 1
    let C : Finset (Bool × Bool × ℕ) := (Finset.univ : Finset Bool) ×ˢ
      ((Finset.univ : Finset Bool) ×ˢ (Finset.range m).filter m.Coprime)
    have hC_card : C.card = 4 * m.totient := by
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_bool,
        Nat.totient]; ring
    have hbound (j₀ j₁ : Fin 2) (hjne : j₀ ≠ j₁) :
        (S.filter fun u ↦ (u j₀).natAbs = m).card ≤ 4 * m.totient := by
      rw [← hC_card]
      refine Finset.card_le_card_of_injOn
        (fun u ↦ (decide (0 ≤ u j₀), decide (0 ≤ u j₁), (u j₁).natAbs)) ?_ ?_
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨huS, hj₀⟩
        rcases Finset.mem_filter.mp huS with ⟨huSh, hgcd⟩
        have hsup : supNorm u = m := mem_shellFinset.mp huSh
        have hcop : m.Coprime (u j₁).natAbs := Nat.dvd_one.mp (hgcd ▸ dvd_vecGcd_iff.mpr fun i ↦ by
          have hi : i = j₀ ∨ i = j₁ := by fin_cases j₀ <;> fin_cases j₁ <;> fin_cases i <;> simp_all
          exact hi.elim (fun h ↦ h ▸ hj₀ ▸ Nat.gcd_dvd_left _ _)
            (fun h ↦ h ▸ Nat.gcd_dvd_right _ _))
        have hlt : (u j₁).natAbs < m :=
          lt_of_le_of_ne ((natAbs_le_supNorm u j₁).trans_eq hsup) fun heq ↦ by
            rw [heq, Nat.coprime_self] at hcop; omega
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcop⟩⟩⟩
      · intro u₁ hu₁ u₂ hu₂ heq
        simp only [Prod.mk.injEq, decide_eq_decide] at heq
        have heq_sign : ∀ {a b : ℤ}, (0 ≤ a ↔ 0 ≤ b) → a.natAbs = b.natAbs → a = b :=
          fun hs ha ↦ (Int.natAbs_eq_natAbs_iff.mp ha).elim id fun h ↦ by omega
        funext i
        have hi : i = j₀ ∨ i = j₁ := by fin_cases j₀ <;> fin_cases j₁ <;> fin_cases i <;> simp_all
        exact hi.elim
          (fun h ↦ h ▸ heq_sign heq.1
            ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm))
          (fun h ↦ h ▸ heq_sign heq.2.1 heq.2.2)
    have hunion : S ⊆ (S.filter fun u ↦ (u 0).natAbs = m) ∪
        (S.filter fun u ↦ (u 1).natAbs = m) := fun u hu ↦ by
      have hsup : supNorm u = m := mem_shellFinset.mp (Finset.mem_filter.mp hu).1
      obtain ⟨i, hi⟩ := exists_natAbs_eq_supNorm u
      fin_cases i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hi.trans hsup⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hi.trans hsup⟩)
    exact ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _)).trans
      ((Nat.add_le_add (hbound 0 1 (by decide)) (hbound 1 0 (by decide))).trans_eq (by ring))

/-- Gcd-stratified cardinality bound on 2D integer shells: for `1 ≤ q`, `d ∣ q`, and `1 ≤ d`,
at most `8 * φ(q / d)` vectors in `shellFinset (Fin 2) q` have coordinate gcd equal to `d`. -/
theorem card_shellFinset_fin_two_vecGcd_eq_le {q d : ℕ} (hq : 1 ≤ q) (hdq : d ∣ q) (hd : 1 ≤ d) :
    ((shellFinset (Fin 2) q).filter fun v ↦ vecGcd v = d).card ≤ 8 * (q / d).totient := by
  refine (Finset.card_le_card_of_injOn primVec ?_ ?_).trans
    (card_shellFinset_fin_two_prim_le (Nat.div_pos (Nat.le_of_dvd hq hdq) hd))
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvSh, hgcd⟩
    have hsup : supNorm v = q := mem_shellFinset.mp hvSh
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, supNorm_zero] at hsup; omega
    exact Finset.mem_filter.mpr
      ⟨mem_shellFinset.mpr (Nat.eq_of_mul_eq_mul_left hd (by
          rw [← hgcd, ← supNorm_eq_vecGcd_mul_supNorm_primVec v, hsup, hgcd,
            Nat.mul_div_cancel' hdq])),
        (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (isUnimodular_primVec_of_ne_zero hv0)⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [← vecGcd_smul_primVec v₁, ← vecGcd_smul_primVec v₂,
      (Finset.mem_filter.mp hv₁).2, (Finset.mem_filter.mp hv₂).2, heq]

/-- Two integer vectors `q, r : ι → ℤ` are parallel if `a • q = b • r` for some
`(a, b) ≠ (0, 0)`. -/
@[expose] def AreParallel {ι : Type*} (q r : ι → ℤ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • q = b • r

lemma areParallel_def {ι : Type*} (q r : ι → ℤ) :
    AreParallel q r = (∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • q = b • r) := rfl

@[grind =] lemma areParallel_iff {ι : Type*} {q r : ι → ℤ} :
    AreParallel q r ↔ ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • q = b • r := Iff.rfl

/-- Every integer vector is parallel to itself. -/
theorem areParallel_refl {ι : Type*} (q : ι → ℤ) : AreParallel q q :=
  ⟨1, 1, Or.inl one_ne_zero, rfl⟩

/-- `Int.AreParallel` is symmetric. -/
theorem areParallel_symm {ι : Type*} {q r : ι → ℤ} (h : AreParallel q r) : AreParallel r q :=
  let ⟨a, b, hab, heq⟩ := h; ⟨b, a, hab.symm, heq.symm⟩

/-- Two nonzero integer vectors over a finite index type are parallel iff their primitive
normalizations agree up to sign. -/
theorem areParallel_iff_primVec_eq_or_neg {ι : Type*} [Fintype ι] {q r : ι → ℤ}
    (hq : q ≠ 0) (hr : r ≠ 0) :
    AreParallel q r ↔ primVec q = primVec r ∨ primVec q = -primVec r := by
  constructor
  · rintro ⟨a, b, hab, heq⟩
    have ha0 : a ≠ 0 := fun ha ↦ by
      subst ha; simp only [zero_smul] at heq
      have hb0 : b = 0 := by
        by_contra hb; apply hr; funext i
        have hi : 0 = b * r i := by simpa [Pi.smul_apply] using congrFun heq i
        exact (mul_eq_zero.mp hi.symm).resolve_left hb
      exact hab.elim (fun h ↦ h rfl) (fun h ↦ h hb0)
    have hq_gcd : vecGcd (primVec q) = 1 :=
      (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (isUnimodular_primVec_of_ne_zero hq)
    have hr_gcd : vecGcd (primVec r) = 1 :=
      (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (isUnimodular_primVec_of_ne_zero hr)
    let A : ℤ := a * (vecGcd q : ℤ); let B : ℤ := b * (vecGcd r : ℤ)
    have hA0 : A ≠ 0 := mul_ne_zero ha0 (Nat.cast_ne_zero.mpr (vecGcd_pos_iff.mpr hq).ne')
    have hAB_smul : A • primVec q = B • primVec r := by
      dsimp [A, B]; rw [mul_smul, mul_smul, vecGcd_smul_primVec, vecGcd_smul_primVec, heq]
    have hAB_abs : A.natAbs = B.natAbs := by
      have h := congrArg vecGcd hAB_smul
      rwa [vecGcd_smul_int, vecGcd_smul_int, hq_gcd, hr_gcd, mul_one, mul_one] at h
    rcases Int.natAbs_eq_natAbs_iff.mp hAB_abs with hAB | hAB
    · left; rw [hAB] at hAB_smul; funext i
      exact mul_left_cancel₀ (hAB ▸ hA0) (by simpa [Pi.smul_apply] using congrFun hAB_smul i)
    · right; rw [hAB] at hAB_smul; funext i
      have hB0 : B ≠ 0 := fun h0 ↦ hA0 (by rw [hAB, h0, neg_zero])
      have hi : -B * primVec q i = B * primVec r i := by
        simpa [Pi.smul_apply] using congrFun hAB_smul i
      exact mul_left_cancel₀ hB0 (by simp only [Pi.neg_apply]; linarith)
  · rintro (h | h)
    · refine ⟨(vecGcd r : ℤ), (vecGcd q : ℤ),
        Or.inl (Nat.cast_ne_zero.mpr (vecGcd_pos_iff.mpr hr).ne'), ?_⟩
      conv_lhs => rw [← vecGcd_smul_primVec q]
      rw [h, smul_comm, vecGcd_smul_primVec]
    · refine ⟨(vecGcd r : ℤ), -(vecGcd q : ℤ),
        Or.inl (Nat.cast_ne_zero.mpr (vecGcd_pos_iff.mpr hr).ne'), ?_⟩
      conv_lhs => rw [← vecGcd_smul_primVec q]
      rw [h, smul_neg, smul_neg, neg_smul, smul_comm, vecGcd_smul_primVec]

/-- Parallel nonzero integer vectors over a finite index type are nonzero integer multiples of a
common primitive vector `k` with `Int.vecGcd k = 1`. -/
theorem exists_primVec_smul_of_areParallel {ι : Type*} [Fintype ι] {q r : ι → ℤ}
    (hq : q ≠ 0) (hr : r ≠ 0) (h : AreParallel q r) :
    ∃ k : ι → ℤ, vecGcd k = 1 ∧ ∃ d e : ℤ, d ≠ 0 ∧ e ≠ 0 ∧ q = d • k ∧ r = e • k := by
  have hk : vecGcd (primVec q) = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (isUnimodular_primVec_of_ne_zero hq)
  have hd0 : (vecGcd q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (vecGcd_pos_iff.mpr hq).ne'
  have he0 : (vecGcd r : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (vecGcd_pos_iff.mpr hr).ne'
  rcases (areParallel_iff_primVec_eq_or_neg hq hr).mp h with hpos | hneg
  · exact ⟨primVec q, hk, (vecGcd q : ℤ), (vecGcd r : ℤ), hd0, he0,
      (vecGcd_smul_primVec q).symm, by rw [hpos, vecGcd_smul_primVec]⟩
  · exact ⟨primVec q, hk, (vecGcd q : ℤ), -(vecGcd r : ℤ), hd0, neg_ne_zero.mpr he0,
      (vecGcd_smul_primVec q).symm, by
        rw [hneg, neg_smul, smul_neg, neg_neg, vecGcd_smul_primVec]⟩

/-- If `q, r : ι → ℤ` are not parallel, then some $2 \times 2$ minor
`q i₁ * r i₂ - q i₂ * r i₁` is nonzero (with `i₁ ≠ i₂`). -/
theorem exists_det_ne_zero_of_not_areParallel {ι : Type*} {q r : ι → ℤ} (h : ¬ AreParallel q r) :
    ∃ i₁ i₂ : ι, i₁ ≠ i₂ ∧ q i₁ * r i₂ - q i₂ * r i₁ ≠ 0 := by
  have hq : q ≠ 0 := fun h0 ↦ h ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : ι, q i₁ ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (funext hall)
  by_contra hdet; push Not at hdet
  refine h ⟨r i₁, q i₁, Or.inr hi₁, funext fun i₂ ↦ ?_⟩
  by_cases heq : i₁ = i₂
  · subst heq; simp [mul_comm]
  · have h0 := hdet i₁ i₂ heq; simp only [Pi.smul_apply, smul_eq_mul]; linarith

-- Positive `[Nontrivial]` witness for `Int.AreParallel` on `Fin 2`.
example : AreParallel (![1, 2] : Fin 2 → ℤ) (![2, 4] : Fin 2 → ℤ) :=
  ⟨2, 1, Or.inl (by decide), by decide⟩

-- Negative `[Nontrivial]` witness for `Int.AreParallel` on `Fin 2`.
example : ¬ AreParallel (![1, 0] : Fin 2 → ℤ) (![0, 1] : Fin 2 → ℤ) := by
  rintro ⟨a, b, hab, heq⟩
  have h0 := congrFun heq 0; have h1 := congrFun heq 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero] at h0 h1
  exact hab.elim (fun ha ↦ ha h0) (fun hb ↦ hb h1.symm)

end Int

/-! ### Section 3: Linear Forms on the Torus and Sprindžuk Chap. 1 Lemmas 8 and 9 -/

namespace DiophantineApproximation

/-- The real linear form `(q · x)_j = ∑ i, q_i x_{i, j}` on `Fin n × Fin m → ℝ`. -/
@[expose] def realLinearForm {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ i : Fin n, (q i : ℝ) * x (i, j)

lemma realLinearForm_def {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    realLinearForm q x = fun j ↦ ∑ i : Fin n, (q i : ℝ) * x (i, j) := rfl

@[simp, grind =] lemma realLinearForm_apply {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ)
    (j : Fin m) : realLinearForm q x j = ∑ i : Fin n, (q i : ℝ) * x (i, j) := rfl

/-- `DiophantineApproximation.realLinearForm q` is measurable. -/
@[fun_prop] theorem measurable_realLinearForm {n m : ℕ} (q : Fin n → ℤ) :
    Measurable (realLinearForm (n := n) (m := m) q) := by
  change Measurable (fun x : Fin n × Fin m → ℝ ↦ fun j : Fin m ↦ ∑ i : Fin n, (q i : ℝ) * x (i, j))
  fun_prop

/-- The toral linear form `(q · x)_j = ∑ i, q_i • x_{i, j}` on `UnitAddTorus (Fin n × Fin m)`. -/
@[expose] def torusLinearForm {n m : ℕ} (q : Fin n → ℤ) (x : UnitAddTorus (Fin n × Fin m)) :
    UnitAddTorus (Fin m) := fun j ↦ ∑ i : Fin n, q i • x (i, j)

lemma torusLinearForm_def {n m : ℕ} (q : Fin n → ℤ) (x : UnitAddTorus (Fin n × Fin m)) :
    torusLinearForm q x = fun j ↦ ∑ i : Fin n, q i • x (i, j) := rfl

@[simp, grind =] lemma torusLinearForm_apply {n m : ℕ} (q : Fin n → ℤ)
    (x : UnitAddTorus (Fin n × Fin m)) (j : Fin m) :
    torusLinearForm q x j = ∑ i : Fin n, q i • x (i, j) := rfl

private lemma continuous_torusLinearForm {n m : ℕ} (q : Fin n → ℤ) :
    Continuous (torusLinearForm (n := n) (m := m) q) := by
  change Continuous (fun x : UnitAddTorus (Fin n × Fin m) ↦
    fun j : Fin m ↦ ∑ i : Fin n, q i • x (i, j))
  fun_prop

/-- `DiophantineApproximation.torusLinearForm q` is measurable. -/
@[fun_prop] theorem measurable_torusLinearForm {n m : ℕ} (q : Fin n → ℤ) :
    Measurable (torusLinearForm (n := n) (m := m) q) := (continuous_torusLinearForm q).measurable

/-- Quotient equivariance between `DiophantineApproximation.realLinearForm` and
`DiophantineApproximation.torusLinearForm`. -/
theorem toUnitAddTorus_realLinearForm {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    toUnitAddTorus (Fin m) (realLinearForm q x) =
      torusLinearForm q (toUnitAddTorus (Fin n × Fin m) x) := by
  funext j
  rw [toUnitAddTorus_apply, realLinearForm_apply, torusLinearForm_apply]
  have hcoe (k : ℤ) (r : ℝ) : k • (r : UnitAddCircle) = ((k : ℝ) * r : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  simp_rw [toUnitAddTorus_apply, hcoe]
  exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _

/-- Scaling `q` by `c : ℤ` scales `torusLinearForm q x` by `c`. -/
theorem torusLinearForm_smul {n m : ℕ} (c : ℤ) (q : Fin n → ℤ)
    (x : UnitAddTorus (Fin n × Fin m)) :
    torusLinearForm (c • q) x = c • torusLinearForm q x := by
  funext j
  simp only [torusLinearForm_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_zsmul (x (i, j)) c (q i)

private def torusLinearFormHom {n m : ℕ} (q : Fin n → ℤ) :
    UnitAddTorus (Fin n × Fin m) →+ UnitAddTorus (Fin m) where
  toFun := torusLinearForm q
  map_zero' := by funext j; simp [torusLinearForm_apply]
  map_add' x y := by funext j; simp [torusLinearForm_apply, smul_add, Finset.sum_add_distrib]

private lemma isProbabilityMeasure_volume_unitAddTorus (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance

/-- **Sprindžuk Chap. 1 Lemma 8**: for every nonzero integer vector `q : Fin n → ℤ`, the toral
linear form `torusLinearForm q` preserves Haar `volume`. -/
theorem measurePreserving_torusLinearForm {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    MeasurePreserving (torusLinearForm (n := n) (m := m) q)
      (volume : Measure (UnitAddTorus (Fin n × Fin m)))
      (volume : Measure (UnitAddTorus (Fin m))) := by
  have := isProbabilityMeasure_volume_unitAddTorus (Fin n × Fin m)
  have := isProbabilityMeasure_volume_unitAddTorus (Fin m)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, q i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (funext hall)
  have hsurj : Function.Surjective (torusLinearFormHom (m := m) q) := fun y ↦ by
    obtain ⟨v, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
    refine ⟨fun p ↦ if p.1 = i₀ then ((v p.2 / (q i₀ : ℝ)) : UnitAddCircle) else 0,
      funext fun j ↦ ?_⟩
    change ∑ i : Fin n, q i • (if i = i₀ then ((v j / (q i₀ : ℝ)) : UnitAddCircle) else 0) =
      (v j : UnitAddCircle)
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    simp only [↓reduceIte, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hi₀)]
  exact (torusLinearFormHom (m := m) q).measurePreserving
    (continuous_torusLinearForm q) hsurj (by simp)

/-- **Sprindžuk Chap. 1 Lemma 9**: for non-parallel `q, r : Fin n → ℤ`, the pair
`(torusLinearForm q, torusLinearForm r)` preserves Haar `volume` into `volume.prod volume`. -/
theorem measurePreserving_prod_torusLinearForm {n m : ℕ} {q r : Fin n → ℤ}
    (hqr : ¬ Int.AreParallel q r) :
    MeasurePreserving
      (fun x : UnitAddTorus (Fin n × Fin m) ↦ (torusLinearForm q x, torusLinearForm r x))
      (volume : Measure (UnitAddTorus (Fin n × Fin m)))
      ((volume : Measure (UnitAddTorus (Fin m))).prod
        (volume : Measure (UnitAddTorus (Fin m)))) := by
  have := isProbabilityMeasure_volume_unitAddTorus (Fin n × Fin m)
  have := isProbabilityMeasure_volume_unitAddTorus (Fin m)
  have : ((volume : Measure (UnitAddTorus (Fin m))).prod
      (volume : Measure (UnitAddTorus (Fin m)))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨i₁, i₂, hne, hdet⟩ := Int.exists_det_ne_zero_of_not_areParallel hqr
  let φ : UnitAddTorus (Fin n × Fin m) →+ UnitAddTorus (Fin m) × UnitAddTorus (Fin m) :=
    (torusLinearFormHom (m := m) q).prod (torusLinearFormHom (m := m) r)
  let D : ℝ := (q i₁ : ℝ) * (r i₂ : ℝ) - (q i₂ : ℝ) * (r i₁ : ℝ)
  have hD : D ≠ 0 := by dsimp [D]; exact_mod_cast hdet
  have hsurj : Function.Surjective φ := fun ⟨y, z⟩ ↦ by
    obtain ⟨u, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe y
    obtain ⟨w, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    let a : Fin m → ℝ := fun j ↦ ((r i₂ : ℝ) * u j - (q i₂ : ℝ) * w j) / D
    let b : Fin m → ℝ := fun j ↦ (-(r i₁ : ℝ) * u j + (q i₁ : ℝ) * w j) / D
    let x : UnitAddTorus (Fin n × Fin m) := fun p ↦
      if p.1 = i₁ then (a p.2 : UnitAddCircle)
      else if p.1 = i₂ then (b p.2 : UnitAddCircle) else 0
    have hpair (c : Fin n → ℤ) (j : Fin m) :
        torusLinearForm c x j = (((c i₁ : ℝ) * a j + (c i₂ : ℝ) * b j : ℝ) : UnitAddCircle) := by
      rw [torusLinearForm_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
        Finset.sum_eq_zero fun i hi ↦ by
          simp [x, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1],
        add_zero, show x (i₁, j) = (a j : UnitAddCircle) by simp [x],
        show x (i₂, j) = (b j : UnitAddCircle) by simp [x, hne.symm],
        ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
        zsmul_eq_mul, zsmul_eq_mul]
    refine ⟨x, Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
    · change torusLinearForm q x j = (u j : UnitAddCircle)
      rw [hpair]; congr 1; dsimp [a, b]; field_simp [hD]; dsimp [D]; ring
    · change torusLinearForm r x j = (w j : UnitAddCircle)
      rw [hpair]; congr 1; dsimp [a, b]; field_simp [hD]; dsimp [D]; ring
  exact φ.measurePreserving
    ((continuous_torusLinearForm q).prodMk (continuous_torusLinearForm r)) hsurj (by simp)

/-- Unit-cube composition of Sprindžuk Chap. 1 Lemma 8. -/
theorem measurePreserving_torusLinearForm_unitCube {n m : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) :
    MeasurePreserving (fun x : Fin n × Fin m → ℝ ↦ toUnitAddTorus (Fin m) (realLinearForm q x))
      ((volume : Measure (Fin n × Fin m → ℝ)).restrict (unitCube (Fin n × Fin m)))
      (volume : Measure (UnitAddTorus (Fin m))) := by
  have heq : (fun x ↦ toUnitAddTorus (Fin m) (realLinearForm q x)) =
      torusLinearForm q ∘ toUnitAddTorus (Fin n × Fin m) := funext (toUnitAddTorus_realLinearForm q)
  exact heq.symm ▸ (measurePreserving_torusLinearForm (m := m) hq).comp
    (measurePreserving_toUnitAddTorus_unitCube (Fin n × Fin m))

/-- Unit-cube composition of Sprindžuk Chap. 1 Lemma 9. -/
theorem measurePreserving_prod_torusLinearForm_unitCube {n m : ℕ} {q r : Fin n → ℤ}
    (hqr : ¬ Int.AreParallel q r) :
    MeasurePreserving (fun x : Fin n × Fin m → ℝ ↦
        (toUnitAddTorus (Fin m) (realLinearForm q x), toUnitAddTorus (Fin m) (realLinearForm r x)))
      ((volume : Measure (Fin n × Fin m → ℝ)).restrict (unitCube (Fin n × Fin m)))
      ((volume : Measure (UnitAddTorus (Fin m))).prod
        (volume : Measure (UnitAddTorus (Fin m)))) := by
  have heq : (fun x ↦ (toUnitAddTorus (Fin m) (realLinearForm q x),
        toUnitAddTorus (Fin m) (realLinearForm r x))) =
      (fun y ↦ (torusLinearForm q y, torusLinearForm r y)) ∘ toUnitAddTorus (Fin n × Fin m) :=
    funext fun x ↦ Prod.ext (toUnitAddTorus_realLinearForm q x) (toUnitAddTorus_realLinearForm r x)
  exact heq.symm ▸ (measurePreserving_prod_torusLinearForm (m := m) hqr).comp
    (measurePreserving_toUnitAddTorus_unitCube (Fin n × Fin m))

end DiophantineApproximation

/-! ### Section 4: Arithmetic Bounds, Lattice-Point Counting, and Gallagher's Overlap Lemma -/

namespace Nat

private lemma prod_Icc_two_one_sub_inv_sq (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Finset.Icc 2 N, (1 - ((k : ℝ) ^ 2)⁻¹) = ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hk_ne, hk1_ne]; ring

/-- Finite Euler product lower bound: for any finite set `S` of primes,
`1 / 4 ≤ ∏ p ∈ S, (1 - p⁻²)`. -/
theorem prod_primeFactors_one_sub_inv_sq_ge {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (1 / 4 : ℝ) ≤ ∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹) := by
  let N : ℕ := max 1 (S.sup id)
  have hN : 1 ≤ N := le_max_left _ _
  have hsub : S ⊆ Finset.Icc 2 N := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(hS p hp).two_le, (Finset.le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have hnn : ∀ k ∈ Finset.Icc 2 N, (0 : ℝ) ≤ 1 - ((k : ℝ) ^ 2)⁻¹ := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith)]
  have hsplit : ∏ k ∈ Finset.Icc 2 N, (1 - ((k : ℝ) ^ 2)⁻¹) ≤
      ∏ p ∈ S, (1 - ((p : ℝ) ^ 2)⁻¹) := by
    rw [← Finset.prod_sdiff hsub]
    exact (mul_le_mul_of_nonneg_right
      (Finset.prod_le_one₀ (fun k hk ↦ hnn k (Finset.mem_sdiff.mp hk).1)
        (fun k _ ↦ by linarith [show (0 : ℝ) ≤ ((k : ℝ) ^ 2)⁻¹ by positivity]))
      (Finset.prod_nonneg fun p hp ↦ hnn p (hsub hp))).trans_eq (one_mul _)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hquarter : (1 / 4 : ℝ) ≤ ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  exact hquarter.trans ((prod_Icc_two_one_sub_inv_sq N hN).symm.trans_le hsplit)

/-- Exact Dirichlet-convolution Euler product for `∑ d ∣ q, (φ(d) / d) * φ(q / d)` when `q ≠ 0`. -/
theorem sum_divisors_totient_div_mul_totient {q : ℕ} (hq : q ≠ 0) :
    ∑ d ∈ q.divisors, ((d.totient : ℝ) / d) * ((q / d).totient : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹) := by
  let g : ArithmeticFunction ℝ := ⟨fun d ↦ (d.totient : ℝ) / (d : ℝ), by simp⟩
  let h : ArithmeticFunction ℝ := ⟨fun d ↦ (d.totient : ℝ), by simp⟩
  have hg : g.IsMultiplicative := ⟨by simp [g], fun {m n} hmn ↦ by
    simp only [g, ArithmeticFunction.coe_mk, Nat.totient_mul hmn, Nat.cast_mul]; ring⟩
  have hh : h.IsMultiplicative := ⟨by simp [h], fun {m n} hmn ↦ by
    simp only [h, ArithmeticFunction.coe_mk, Nat.totient_mul hmn, Nat.cast_mul]⟩
  have hconv (n : ℕ) : (g * h) n =
      ∑ d ∈ n.divisors, ((d.totient : ℝ) / d) * ((n / d).totient : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ g a * h b)]; rfl
  have hpp (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
      (g * h) (p ^ k) = (p : ℝ) ^ k * (1 - ((p : ℝ) ^ 2)⁻¹) := by
    rw [hconv, Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hrange : Finset.range (k + 1) =
        insert 0 ((Finset.range k).map ⟨(· + 1), Nat.succ_injective⟩) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · intro hj; rcases j with _ | j'
        · exact Or.inl rfl
        · exact Or.inr ⟨j', by omega, rfl⟩
      · rintro (rfl | ⟨j', hj', rfl⟩) <;> omega
    rw [hrange, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.totient_one, Nat.cast_one, div_one,
      Nat.div_one, one_mul]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hp.one_le
    have htail : ∑ j ∈ Finset.range k,
        (((p ^ (j + 1)).totient : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ)) *
          ((p ^ k / p ^ (j + 1)).totient : ℝ) = (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ (k - 1) := by
      have hterm : ∀ j ∈ Finset.range k,
          (((p ^ (j + 1)).totient : ℝ) / ((p ^ (j + 1) : ℕ) : ℝ)) *
            ((p ^ k / p ^ (j + 1)).totient : ℝ) =
          (1 - (p : ℝ)⁻¹) * ((p ^ (k - 1 - j)).totient : ℝ) := fun j hj ↦ by
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [show p ^ k / p ^ (j + 1) = p ^ (k - 1 - j) by
            rw [Nat.pow_div (by omega) hp.pos]; congr 1; omega,
          Nat.totient_prime_pow_succ hp j]
        congr 1; push_cast; rw [hp1, pow_succ]; field_simp [hp_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; congr 1
      have hnat : ∑ j ∈ Finset.range k, (p ^ (k - 1 - j)).totient = p ^ (k - 1) := by
        rw [← Nat.sum_totient (p ^ (k - 1)), Nat.divisors_prime_pow hp, Finset.sum_map]
        simpa [Nat.sub_add_cancel hk] using Finset.sum_range_reflect (fun r ↦ (p ^ r).totient) k
      exact_mod_cast hnat
    rw [htail, Nat.totient_prime_pow hp hk]
    push_cast; rw [hp1, show (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) by
      rw [← pow_succ, Nat.sub_add_cancel hk]]; field_simp [hp_ne]; ring
  rw [← hconv, (hg.mul hh).multiplicative_factorization (g * h) hq, Finsupp.prod,
    Nat.support_factorization,
    Finset.prod_congr rfl fun p hp ↦ hpp p (q.factorization p) (Nat.prime_of_mem_primeFactors hp)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))),
    Finset.prod_mul_distrib]
  congr 1; exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq).symm

/-- Lower bound `(1 / 4) * q ≤ ∑ d ∣ q, (φ(d) / d) * φ(q / d)` for every `q : ℕ`. -/
theorem quarter_mul_le_sum_divisors_totient_div_mul_totient (q : ℕ) :
    (1 / 4 : ℝ) * (q : ℝ) ≤ ∑ d ∈ q.divisors, ((d.totient : ℝ) / d) * ((q / d).totient : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · rw [sum_divisors_totient_div_mul_totient hq, mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (prod_primeFactors_one_sub_inv_sq_ge fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
      (Nat.cast_nonneg q)

/-- For every natural number `q`, `φ(q) * σ₁(q) ≤ q ^ 2`. -/
theorem totient_mul_sigma_le_sq (q : ℕ) :
    q.totient * ArithmeticFunction.sigma 1 q ≤ q ^ 2 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hphi : q.totient = ∏ p ∈ q.primeFactors, (p ^ q.factorization p).totient := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.multiplicative_factorization Nat.totient (fun _ _ h ↦ Nat.totient_mul h)
          Nat.totient_one hq
    have hsig : ArithmeticFunction.sigma 1 q =
        ∏ p ∈ q.primeFactors, ArithmeticFunction.sigma 1 (p ^ q.factorization p) := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hq
    have hq2 : q ^ 2 = ∏ p ∈ q.primeFactors, (p ^ q.factorization p) ^ 2 :=
      (congrArg (· ^ 2) (Nat.prod_primeFactors_pow_factorization hq)).trans
        (Finset.prod_pow _ _ _).symm
    rw [hphi, hsig, ← Finset.prod_mul_distrib, hq2]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set k := q.factorization p
    have hk : 1 ≤ k :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization q ▸ hp))
    rw [Nat.totient_prime_pow hp_prime hk, ArithmeticFunction.sigma_one_apply_prime_pow hp_prime]
    have hgeom := geom_sum_mul_add (p - 1) (k + 1)
    rw [Nat.sub_add_cancel hp_prime.one_le, mul_comm] at hgeom
    calc p ^ (k - 1) * (p - 1) * ∑ j ∈ Finset.range (k + 1), p ^ j
        = p ^ (k - 1) * ((p - 1) * ∑ j ∈ Finset.range (k + 1), p ^ j) := by ring
      _ ≤ p ^ (k - 1) * p ^ (k + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = (p ^ k) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega

/-- Strictness witness for `Nat.totient_mul_sigma_le_sq`: at `q = 6`, `2 * 12 < 36`. -/
theorem totient_mul_sigma_lt_sq_six :
    Nat.totient 6 * ArithmeticFunction.sigma 1 6 < 6 ^ 2 := by
  rw [ArithmeticFunction.sigma_one_apply]; decide

/-- For every `d : ℕ`, `∑ e ∈ Finset.Icc 1 d, Nat.gcd d e ≤ d * τ(d)`. -/
theorem sum_gcd_le_mul_card_divisors (d : ℕ) :
    ∑ e ∈ Finset.Icc 1 d, Nat.gcd d e ≤ d * d.divisors.card := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e ↦ Nat.gcd d e) (t := d.divisors)
      (fun e _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left d e, hd⟩)]
    refine (Finset.sum_le_sum fun g hg ↦ ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
    have hgd : g ∣ d := Nat.dvd_of_mem_divisors hg
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgd hd_pos
    have hsub : (Finset.Icc 1 d).filter (fun e ↦ Nat.gcd d e = g) ⊆
        (Finset.Icc 1 (d / g)).image (g * ·) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heIcc, heg⟩
      rcases Finset.mem_Icc.mp heIcc with ⟨he1, hed⟩
      rcases heg ▸ Nat.gcd_dvd_right d e with ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
        ⟨Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at he1,
          (Nat.le_div_iff_mul_le hg_pos).mpr (mul_comm g k ▸ hed)⟩, rfl⟩
    rw [Finset.sum_congr rfl (fun _ he ↦ (Finset.mem_filter.mp he).2), Finset.sum_const,
      smul_eq_mul]
    exact (Nat.mul_le_mul_right g ((Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])))).trans_eq
      (Nat.div_mul_cancel hgd)

/-- Asymptotic decay of the divisor-to-totient ratio: `τ(n) / φ(n) → 0` as `n → ∞`. -/
theorem tendsto_card_divisors_div_totient :
    Filter.Tendsto (fun n : ℕ ↦ (n.divisors.card : ℝ) / (n.totient : ℝ))
      Filter.atTop (nhds 0) := by
  let C : ℝ := divisorRpowBoundConst (1 / 4)
  have hupper : Filter.Tendsto (fun n : ℕ ↦ C ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul (C ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hupper
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hphi_pos : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hratio : (n : ℝ) / (n.totient : ℝ) ≤ (n.divisors.card : ℝ) := by
    rw [div_totient_eq_prod_primeFactors hn0]
    refine ((Finset.prod_le_prod₀
      (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun p hp ↦ by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [div_le_iff₀ (by linarith)]; linarith)).trans_eq (Finset.prod_const 2)).trans
      (by exact_mod_cast two_pow_card_primeFactors_le_card_divisors hn0)
  have htau2 : (n.divisors.card : ℝ) ^ 2 ≤ C ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 4) n) 2
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hn_pos.le,
      show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num] at hsq
    exact hsq
  calc (n.divisors.card : ℝ) / (n.totient : ℝ)
      = ((n.divisors.card : ℝ) / (n : ℝ)) * ((n : ℝ) / (n.totient : ℝ)) := by
          field_simp [hn_pos.ne', hphi_pos.ne']
    _ ≤ (n.divisors.card : ℝ) ^ 2 / (n : ℝ) :=
          (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
    _ ≤ (C ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right htau2 hn_pos.le
    _ = C ^ 2 * ((n : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hn_pos.ne']; norm_num

end Nat

namespace Int

/-- Open-interval integer counting: for every `a : ℝ` and `L ≥ 0`, `{k : ℤ | (k : ℝ) ∈ (a, a + L)}`
is finite and its cardinality differs from `L` by at most `1`. -/
theorem card_int_mem_Ioo_sub_le (a : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    {k : ℤ | (k : ℝ) ∈ Set.Ioo a (a + L)}.Finite ∧
      |(({k : ℤ | (k : ℝ) ∈ Set.Ioo a (a + L)}).ncard : ℝ) - L| ≤ 1 := by
  let F : Finset ℤ := Finset.Icc (⌊a⌋ + 1) (⌈a + L⌉ - 1)
  have hS : {k : ℤ | (k : ℝ) ∈ Set.Ioo a (a + L)} = (F : Set ℤ) := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Finset.mem_coe, F, Finset.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by have := Int.floor_lt.mpr h1; omega,
        by have := Int.lt_ceil.mpr h2; omega⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Int.floor_lt.mp (by omega), Int.lt_ceil.mp (by omega)⟩⟩
  rw [hS]; refine ⟨F.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset, Int.card_Icc]
  set d : ℤ := ⌈a + L⌉ - 1 + 1 - (⌊a⌋ + 1)
  have hd_cast : (d : ℝ) = (⌈a + L⌉ : ℝ) - (⌊a⌋ : ℝ) - 1 := by dsimp [d]; push_cast; ring
  have hd_lo : L - 1 ≤ (d : ℝ) := by rw [hd_cast]; linarith [Int.floor_le a, Int.le_ceil (a + L)]
  have hd_hi : (d : ℝ) < L + 1 := by
    rw [hd_cast]; linarith [Int.lt_floor_add_one a, Int.ceil_lt_add_one (a + L)]
  by_cases hdn : 0 ≤ d
  · rw [show ((d.toNat : ℕ) : ℝ) = (d : ℝ) by exact_mod_cast Int.toNat_of_nonneg hdn, abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hneg : d ≤ 0 := by omega
    have : (d : ℝ) ≤ 0 := by exact_mod_cast hneg
    rw [Int.toNat_eq_zero.mpr hneg, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg hL]; linarith

private lemma abs_fin_prod_sub_pow_le {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x)
    {a : Fin m → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha_close : ∀ j, |a j - x| ≤ 1) :
    |(∏ j : Fin m, a j) - x ^ m| ≤ (m : ℝ) * (x + 1) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simpa [Fin.prod_univ_one] using ha_close 0
  | succ k hk ih =>
    rw [Fin.prod_univ_castSucc, pow_succ,
      show (∏ i : Fin k, a i.castSucc) * a (Fin.last k) - x ^ k * x =
        ((∏ i : Fin k, a i.castSucc) - x ^ k) * a (Fin.last k) +
          x ^ k * (a (Fin.last k) - x) by ring]
    have hlast : a (Fin.last k) ≤ x + 1 := by linarith [(abs_le.mp (ha_close (Fin.last k))).2]
    have hstep : ((k : ℝ) * (x + 1) ^ (k - 1)) * (x + 1) = (k : ℝ) * (x + 1) ^ k := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    calc |((∏ i : Fin k, a i.castSucc) - x ^ k) * a (Fin.last k) + x ^ k * (a (Fin.last k) - x)|
        ≤ |(∏ i : Fin k, a i.castSucc) - x ^ k| * a (Fin.last k) + x ^ k * |a (Fin.last k) - x| :=
          (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_mul, abs_of_nonneg (ha_nn _), abs_of_nonneg (pow_nonneg hx k)])
      _ ≤ ((k : ℝ) * (x + 1) ^ (k - 1)) * (x + 1) + (x + 1) ^ k * 1 :=
          add_le_add (mul_le_mul (ih (fun j ↦ ha_nn j.castSucc) (fun j ↦ ha_close j.castSucc))
            hlast (ha_nn _) (by positivity))
            (mul_le_mul (pow_le_pow_left₀ hx (by linarith) k) (ha_close _) (abs_nonneg _)
              (by positivity))
      _ = (((k + 1 : ℕ) : ℝ)) * (x + 1) ^ (k + 1 - 1) := by
          rw [hstep, Nat.add_sub_cancel]; push_cast; ring

/-- Scaled open-box lattice-point counting in `ℤ^m`: for `m ≥ 1`, `l ≥ 1`, `L ≥ 0`, and
`c : Fin m → ℝ`, `{k : Fin m → ℤ | ∀ j, l * k j ∈ (c j, c j + L)}` is finite and its cardinality
approximates `(L / l)^m` within `(m + 2) * 2^m * ((L / l)^(m - 1) + 1)`. -/
theorem card_lattice_mem_openBox_sub_le {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) {L : ℝ} (hL : 0 ≤ L)
    (c : Fin m → ℝ) :
    {k : Fin m → ℤ | ∀ j, ((l : ℝ) * (k j : ℝ)) ∈ Set.Ioo (c j) (c j + L)}.Finite ∧
      |(({k : Fin m → ℤ | ∀ j, ((l : ℝ) * (k j : ℝ)) ∈ Set.Ioo (c j) (c j + L)}).ncard : ℝ) -
          (L / (l : ℝ)) ^ m| ≤
        ((m + 2 : ℝ) * (2 : ℝ) ^ m) * ((L / (l : ℝ)) ^ (m - 1) + 1) := by
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  set x : ℝ := L / (l : ℝ)
  have hx : 0 ≤ x := div_nonneg hL hl_pos.le
  let T (j : Fin m) : Set ℤ := {k : ℤ | (k : ℝ) ∈ Set.Ioo (c j / (l : ℝ)) (c j / (l : ℝ) + x)}
  have hT (j : Fin m) : (T j).Finite ∧ |((T j).ncard : ℝ) - x| ≤ 1 :=
    card_int_mem_Ioo_sub_le (c j / (l : ℝ)) hx
  let F : Finset (Fin m → ℤ) := Fintype.piFinset fun j ↦ (hT j).1.toFinset
  have hS : {k : Fin m → ℤ | ∀ j, ((l : ℝ) * (k j : ℝ)) ∈ Set.Ioo (c j) (c j + L)} =
      (F : Set (Fin m → ℤ)) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Finset.mem_coe, F, Fintype.mem_piFinset,
      Set.Finite.mem_toFinset, T]
    exact forall_congr' fun j ↦ by rw [div_lt_iff₀' hl_pos, ← add_div, lt_div_iff₀' hl_pos]
  rw [hS]; refine ⟨F.finite_toSet, ?_⟩
  have hcard : (F.card : ℝ) = ∏ j : Fin m, ((T j).ncard : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j _ ↦
      congrArg Nat.cast (Set.ncard_eq_toFinset_card (T j) (hT j).1).symm
  rw [Set.ncard_coe_finset, hcard]
  have h2 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le m 1)
  have hpow : (x + 1) ^ (m - 1) ≤ (2 : ℝ) ^ m * (x ^ (m - 1) + 1) := by
    rcases le_total x 1 with hx1 | hx1
    · exact ((pow_le_pow_left₀ (by linarith) (by linarith) (m - 1)).trans h2).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hx (m - 1)]))
    · exact ((pow_le_pow_left₀ (by linarith) (by linarith) (m - 1)).trans_eq
        (mul_pow 2 x (m - 1))).trans
        (mul_le_mul h2 (by linarith) (pow_nonneg hx (m - 1)) (by positivity))
  exact (abs_fin_prod_sub_pow_le hm hx (fun j ↦ Nat.cast_nonneg _) (fun j ↦ (hT j).2)).trans
    ((mul_le_mul (show (m : ℝ) ≤ m + 2 by linarith) hpow (by positivity)
      (by positivity)).trans_eq (by ring))

end Int

namespace DiophantineApproximation

/-- The symmetric open cube `(-δ, δ)^m ⊆ ℝ^m`. -/
@[expose] def openCube (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-δ) δ

lemma openCube_def (m : ℕ) (δ : ℝ) : openCube m δ = Set.univ.pi fun _ ↦ Set.Ioo (-δ) δ := rfl

@[simp, grind =] lemma mem_openCube {m : ℕ} {δ : ℝ} {x : Fin m → ℝ} :
    x ∈ openCube m δ ↔ ∀ j, -δ < x j ∧ x j < δ := by simp [openCube_def]

/-- Every symmetric open cube `DiophantineApproximation.openCube m δ` is measurable. -/
theorem measurableSet_openCube (m : ℕ) (δ : ℝ) : MeasurableSet (openCube m δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- For `δ ≥ 0`, `volume (openCube m δ) = ENNReal.ofReal ((2 * δ) ^ m)`. -/
theorem volume_openCube (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (volume : Measure (Fin m → ℝ)) (openCube m δ) = ENNReal.ofReal ((2 * δ) ^ m) := by
  rw [openCube_def, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Ioo, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow (by positivity) m).symm

private lemma tsum_volume_Ioo_inter_le_one {a b : ℝ} (hb : 0 ≤ b) :
    ∑' k : ℤ, (volume : Measure ℝ) (Set.Ioo (-a) a ∩ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) ≤
      ENNReal.ofReal (4 * a * b + 2 * a) := by
  have hterm (k : ℤ) : (volume : Measure ℝ) (Set.Ioo (-a) a ∩ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) =
      ∫⁻ x in Set.Ioo (-a) a,
        Set.indicator (Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) (fun _ ↦ (1 : ℝ≥0∞)) x := by
    rw [lintegral_indicator measurableSet_Ioo, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioo, Set.inter_comm]
  simp_rw [hterm]
  rw [← lintegral_tsum fun k ↦ (measurable_const.indicator measurableSet_Ioo).aemeasurable]
  have hpt (x : ℝ) :
      (∑' k : ℤ, Set.indicator (Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) (fun _ ↦ (1 : ℝ≥0∞)) x) ≤
        ENNReal.ofReal (2 * b + 1) := by
    let Sx : Set ℤ := {k : ℤ | (k : ℝ) ∈ Set.Ioo (x - b) (x + b)}
    have hSx := Int.card_int_mem_Ioo_sub_le (x - b) (show (0 : ℝ) ≤ 2 * b by linarith)
    rw [show {k : ℤ | (k : ℝ) ∈ Set.Ioo (x - b) (x - b + 2 * b)} = Sx by
      ext k; simp [Sx, show x - b + 2 * b = x + b by ring]] at hSx
    have hind (k : ℤ) : Set.indicator (Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b))
        (fun _ ↦ (1 : ℝ≥0∞)) x = if k ∈ hSx.1.toFinset then 1 else 0 := by
      by_cases hk : k ∈ hSx.1.toFinset
      · have hmem : x ∈ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b) := by
          rw [Set.Finite.mem_toFinset] at hk; exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
        simp [hk, hmem]
      · have hnmem : x ∉ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b) := fun hmem ↦ hk (by
          rw [Set.Finite.mem_toFinset]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩)
        simp [hk, hnmem]
    simp_rw [hind]
    rw [tsum_eq_sum (s := hSx.1.toFinset) fun k hk ↦ by simp [hk],
      Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun k hk ↦ by simp [hk],
      Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Set.ncard_eq_toFinset_card _ hSx.1, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hSx.2).2])
  exact (lintegral_mono hpt).trans_eq (by
    rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
      ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring)

private lemma tsum_volume_Ioo_inter_le_eight {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 1 < a + b) :
    ∑' k : ℤ, (volume : Measure ℝ) (Set.Ioo (-a) a ∩ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) ≤
      ENNReal.ofReal (8 * a * b) := by
  have hsymm :
      ∑' k : ℤ, (volume : Measure ℝ) (Set.Ioo (-a) a ∩ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b)) =
        ∑' k : ℤ, (volume : Measure ℝ) (Set.Ioo (-b) b ∩ Set.Ioo ((k : ℝ) - a) ((k : ℝ) + a)) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hpre : ((· + ((-k : ℤ) : ℝ)) ⁻¹'
        (Set.Ioo (-a) a ∩ Set.Ioo (((-k : ℤ) : ℝ) - b) (((-k : ℤ) : ℝ) + b))) =
        Set.Ioo (-b) b ∩ Set.Ioo ((k : ℝ) - a) ((k : ℝ) + a) := by
      ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo, Int.cast_neg]
      exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
    simpa [Equiv.neg_apply, ← hpre] using (measure_preimage_add_right volume ((-k : ℤ) : ℝ)
      (Set.Ioo (-a) a ∩ Set.Ioo (((-k : ℤ) : ℝ) - b) (((-k : ℤ) : ℝ) + b))).symm
  rcases le_total a b with hle | hle
  · exact (tsum_volume_Ioo_inter_le_one hb).trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · exact hsymm ▸ (tsum_volume_Ioo_inter_le_one ha).trans (ENNReal.ofReal_le_ofReal (by nlinarith))

private lemma tsum_fin_prod_ennreal (m : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑' k : Fin m → ℤ, ∏ j : Fin m, f (k j) = (∑' k : ℤ, f k) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
    rw [← e.tsum_eq,
      show (fun p : ℤ × (Fin m → ℤ) ↦ ∏ j : Fin (m + 1), f (e p j)) =
        fun p : ℤ × (Fin m → ℤ) ↦ f p.1 * ∏ j : Fin m, f (p.2 j) from
      funext fun ⟨_, _⟩ ↦ by rw [Fin.prod_univ_succ]; simp [e], tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]; rw [ENNReal.tsum_mul_right, ih, pow_succ']

/-- **Gallagher's overlap lemma (`[Gal65, Lemma 1]`, `ENNReal` form)**: for all `m : ℕ` and
`0 ≤ a`, `0 ≤ b`, the sum of volumes of overlaps of `openCube m a` with all nonzero integer
translates of `openCube m b` is at most `ENNReal.ofReal ((8 * a * b) ^ m)`. -/
theorem tsum_volume_openCube_inter_add_int_le {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑' k : {k : Fin m → ℤ // k ≠ 0},
        (volume : Measure (Fin m → ℝ))
          (openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k.val j : ℝ)) '' openCube m b)) ≤
      ENNReal.ofReal ((8 * a * b) ^ m) := by
  let f : ℤ → ℝ≥0∞ := fun k ↦
    (volume : Measure ℝ) (Set.Ioo (-a) a ∩ Set.Ioo ((k : ℝ) - b) ((k : ℝ) + b))
  have hvol (k : Fin m → ℤ) :
      (volume : Measure (Fin m → ℝ))
          (openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k j : ℝ)) '' openCube m b)) =
        ∏ j : Fin m, f (k j) := by
    have hinter : openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k j : ℝ)) '' openCube m b) =
        Set.univ.pi fun j : Fin m ↦ Set.Ioo (-a) a ∩ Set.Ioo ((k j : ℝ) - b) ((k j : ℝ) + b) := by
      ext x
      simp only [Set.mem_inter_iff, mem_openCube, Set.mem_image, Set.mem_univ_pi, Set.mem_Ioo]
      refine ⟨fun ⟨hx, y, hy, hyx⟩ j ↦ ?_, fun h ↦
        ⟨fun j ↦ (h j).1, fun j ↦ x j - (k j : ℝ),
          fun j ↦ ⟨by linarith [(h j).2.1], by linarith [(h j).2.2]⟩, funext fun j ↦ by simp⟩⟩
      have hxj : y j + (k j : ℝ) = x j := congrFun hyx j
      exact ⟨hx j, ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩⟩
    rw [hinter, MeasureTheory.volume_pi_pi]
  simp_rw [hvol]
  by_cases hab : a + b ≤ 1
  · have hzero : ∀ k : {k : Fin m → ℤ // k ≠ 0}, ∏ j : Fin m, f (k.val j) = 0 := fun ⟨k, hk⟩ ↦ by
      obtain ⟨j, hj⟩ : ∃ j : Fin m, k j ≠ 0 := by
        by_contra hall; push Not at hall; exact hk (funext hall)
      refine Finset.prod_eq_zero (Finset.mem_univ j) (by
        have hempty : Set.Ioo (-a) a ∩ Set.Ioo ((k j : ℝ) - b) ((k j : ℝ) + b) = ∅ := by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          have hk1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
          rcases le_or_gt 0 (k j : ℝ) with hp | hn
          · rw [abs_of_nonneg hp] at hk1; linarith
          · rw [abs_of_neg hn] at hk1; linarith
        simp [f, hempty])
    simp [hzero]
  · push Not at hab
    have hsub_le : (∑' k : {k : Fin m → ℤ // k ≠ 0}, ∏ j : Fin m, f (k.val j)) ≤
        ∑' k : Fin m → ℤ, ∏ j : Fin m, f (k j) := by
      change (∑' k : ↑{k : Fin m → ℤ | k ≠ 0}, ∏ j : Fin m, f (k.val j)) ≤ _
      rw [tsum_subtype {k : Fin m → ℤ | k ≠ 0} (fun k ↦ ∏ j : Fin m, f (k j))]
      exact tsum_le_tsum fun k ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) k
    exact (hsub_le.trans_eq (tsum_fin_prod_ennreal m f)).trans
      ((pow_le_pow_left (tsum_volume_Ioo_inter_le_eight ha hb hab) m).trans_eq
        (ENNReal.ofReal_pow (by positivity) m).symm)

/-- Summability guard for the `volume.real` form of Gallagher's overlap lemma. -/
theorem summable_volume_real_openCube_inter_add_int {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable fun k : {k : Fin m → ℤ // k ≠ 0} ↦ (volume : Measure (Fin m → ℝ)).real
      (openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k.val j : ℝ)) '' openCube m b)) := by
  simpa only [Measure.real] using ENNReal.summable_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (tsum_volume_openCube_inter_add_int_le ha hb))

/-- **Gallagher's overlap lemma (`[Gal65, Lemma 1]`, `volume.real` form)**: for all `m : ℕ` and
`0 ≤ a`, `0 ≤ b`, the real-valued sum of overlap volumes with all nonzero integer translates is at
most `(8 * a * b) ^ m`. -/
theorem tsum_volume_real_openCube_inter_add_int_le {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑' k : {k : Fin m → ℤ // k ≠ 0}, (volume : Measure (Fin m → ℝ)).real
        (openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k.val j : ℝ)) '' openCube m b)) ≤
      (8 * a * b) ^ m := by
  have hfin (k : {k : Fin m → ℤ // k ≠ 0}) : (volume : Measure (Fin m → ℝ))
      (openCube m a ∩ ((fun y : Fin m → ℝ ↦ y + fun j ↦ (k.val j : ℝ)) '' openCube m b)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [volume_openCube m ha]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_left)
  simp only [Measure.real]; rw [← ENNReal.tsum_toReal_eq hfin]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (tsum_volume_openCube_inter_add_int_le ha hb)

end DiophantineApproximation
