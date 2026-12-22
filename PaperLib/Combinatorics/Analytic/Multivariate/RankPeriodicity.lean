module

public import PaperLib.Combinatorics.Analytic.Multivariate.Defs
public import Mathlib.Data.Finsupp.Interval

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Support Lattice, Rank, and Aperiodicity of Multivariate Generating Series

Integer kernel bases and orthogonal complements for integer lattices, support rank
characterizations, variable-elimination reductions, coordinate-basis criteria for full rank and
aperiodicity, and cumulative box-sum extraction via division by $\prod_{j=1}^d (1 - z_j)$.

## Main declarations

- `Rat.exists_int_vec_mul_den`: clears denominators of a rational vector $u \in \mathbb{Q}^d$ to
  produce an integer vector $p \in \mathbb{Z}^d$ and $q \ge 1$ with $p = q u$.
- `Submodule.intOrthogonal`: orthogonal complement submodule
  $\{x \in K^d \mid \forall v \in E,\, \sum_j v_j x_j = 0\}$ of an integer set
  $E \subseteq \mathbb{Z}^d$.
- `Submodule.finrank_intOrthogonal_real`,
  `Submodule.exists_int_orthogonal_family_of_finrank_span_eq`,
  `Submodule.exists_int_orthogonal_family_of_int_set`: dimension $d - k$ and existence of $d - k$
  $\mathbb{R}$-linearly independent integer orthogonal vectors for any $E \subseteq \mathbb{Z}^d$
  of real span dimension $k$.
- `Submodule.exists_int_div_of_finrank_span_eq`,
  `Submodule.exists_int_div_of_orthogonal_last_one`: rationality of any vector $t \in \mathbb{R}^d$
  having integer inner products with a full-rank set $E \subseteq \mathbb{Z}^d$.
- `Matrix.exists_int_basis_ker_of_int`, `Matrix.exists_ne_zero_int_mulVec_eq_zero`: integer basis
  vectors for the right kernel of an integer matrix.
- `MvPowerSeries.exists_int_orthogonal_of_supportRank`,
  `MvPowerSeries.supportRank_le_of_int_orthogonal`,
  `MvPowerSeries.not_hasFullRank_of_subsingleton_coeffSupport`: support rank characterization via
  integer quasi-homogeneity relations.
- `MvPowerSeries.coeff_eq_zero_of_sum_ne`, `MvPowerSeries.coord_eq_of_mem_coeffSupport`,
  `MvPowerSeries.coord_eq_div_of_mem_coeffSupport`,
  `MvPowerSeries.coeff_eq_zero_of_not_dvd_of_forall_mem_coeffSupport`: variable elimination and
  periodicity support constraints.
- `MvPowerSeries.hasFullRank_of_translate_basis_mem_coeffSupport`,
  `MvPowerSeries.isAperiodic_of_translate_basis_mem_coeffSupport`,
  `MvPowerSeries.hasFullRank_of_zero_and_single_mem_coeffSupport`,
  `MvPowerSeries.isAperiodic_of_zero_and_single_mem_coeffSupport`: translated and standard
  coordinate-basis criteria for full rank and aperiodicity.
- `MvPowerSeries.coeff_divProdOneSub`: cumulative box-sum identity for coefficients of
  `MvPowerSeries.divProdOneSub`.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Rat

/-- Clears denominators of a rational vector $u \in \mathbb{Q}^d$, producing a positive natural
number $q \ge 1$ and an integer vector $p \in \mathbb{Z}^d$ such that $(p_j : \mathbb{Q}) = q u_j$
for every coordinate $j$. -/
theorem exists_int_vec_mul_den {d : ℕ} (u : Fin d → ℚ) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ p : Fin d → ℤ, ∀ j : Fin d, (p j : ℚ) = (q : ℚ) * u j := by
  let q : ℕ := ∏ j : Fin d, (u j).den
  have hq_pos : 0 < q := Finset.prod_pos fun j _ ↦ (u j).den_pos
  refine ⟨q, hq_pos, fun j ↦ (u j).num * ((q / (u j).den : ℕ) : ℤ), fun j ↦ ?_⟩
  have hdvd : (u j).den ∣ q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hmul : ((q / (u j).den : ℕ) : ℚ) * ((u j).den : ℚ) = (q : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum : ((u j).num : ℚ) = u j * ((u j).den : ℚ) := by
    have hdiv := Rat.num_div_den (u j)
    have hnz : ((u j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u j).den_nz
    exact (div_eq_iff hnz).mp hdiv
  rw [Int.cast_mul, Int.cast_natCast, hnum, mul_assoc, mul_comm ((u j).den : ℚ), hmul, mul_comm]

end Rat

namespace Submodule

/-- The orthogonal complement submodule
$\{x \in K^d \mid \forall v \in E,\, \sum_{j=1}^d v_j x_j = 0\}$ of a subset
$E \subseteq \mathbb{Z}^d$ over a commutative ring $K$. -/
def intOrthogonal (K : Type*) [CommRing K] {d : ℕ} (E : Set (Fin d → ℤ)) :
    Submodule K (Fin d → K) where
  carrier := {x : Fin d → K | ∀ v ∈ E, ∑ j : Fin d, (v j : K) * x j = 0}
  zero_mem' := by
    intro v _
    simp
  add_mem' := by
    intro x y hx hy v hv
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hx v hv, hy v hv, add_zero]
  smul_mem' := by
    intro c x hx v hv
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin d, (v j : K) * (c * x j) = c * ∑ j : Fin d, (v j : K) * x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, hx v hv, mul_zero]

/-- Unfolding definition of `Submodule.intOrthogonal`. -/
theorem intOrthogonal_def (K : Type*) [CommRing K] {d : ℕ} (E : Set (Fin d → ℤ)) :
    (intOrthogonal K E : Set (Fin d → K)) =
      {x : Fin d → K | ∀ v ∈ E, ∑ j : Fin d, (v j : K) * x j = 0} := by
  rfl

@[simp, grind =]
theorem mem_intOrthogonal_iff {K : Type*} [CommRing K] {d : ℕ}
    {E : Set (Fin d → ℤ)} {x : Fin d → K} :
    x ∈ intOrthogonal K E ↔ ∀ v ∈ E, ∑ j : Fin d, (v j : K) * x j = 0 := by
  rfl

/-- For any linearly independent family of vectors $v : \iota \to (\mathrm{Fin}\, d \to K)$ over a
field $K$, there exists a dual family of vectors $a : \iota \to (\mathrm{Fin}\, d \to K)$
satisfying $\sum_j v_{i', j} a_{i, j} = \delta_{i', i}$. -/
private theorem exists_dual_vectors_of_linearIndependent {K : Type*} [Field K] {d : ℕ}
    {ι : Type*} [DecidableEq ι] {v : ι → (Fin d → K)} (hv : LinearIndependent K v) :
    ∃ a : ι → (Fin d → K), ∀ i i' : ι,
      ∑ j : Fin d, v i' j * a i j = if i' = i then 1 else 0 := by
  let W := Submodule.span K (Set.range v)
  obtain ⟨ret, hret⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let f : ι → ((Fin d → K) →ₗ[K] K) :=
    fun i ↦ ((FunLike.evalLinearMap K (ι →₀ K) i).comp hv.repr).comp ret
  refine ⟨fun i j ↦ f i (Pi.single j 1), fun i i' ↦ ?_⟩
  have hdecomp : v i' = ∑ j : Fin d, v i' j • (Pi.single j (1 : K) : Fin d → K) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hmap : f i (v i') = ∑ j : Fin d, v i' j * f i (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [← hmap]
  have hmem : v i' ∈ W := Submodule.subset_span ⟨i', rfl⟩
  have hret_v : ret (v i') = ⟨v i', hmem⟩ := LinearMap.congr_fun hret ⟨v i', hmem⟩
  change FunLike.evalLinearMap K (ι →₀ K) i (hv.repr (ret (v i'))) = if i' = i then 1 else 0
  rw [hret_v]
  have hrepr : hv.repr ⟨v i', hmem⟩ = Finsupp.single i' 1 := by
    simpa using hv.repr_eq_single i' ⟨v i', hmem⟩ rfl
  rw [hrepr]
  simp [Finsupp.single_apply, eq_comm]

/-- Linear independence of rational vectors in $\mathbb{Q}^d$ transfers to $\mathbb{R}$-linear
independence of their real casts in $\mathbb{R}^d$. -/
theorem linearIndependent_real_of_rat {d : ℕ} {ι : Type*} [Finite ι]
    {v : ι → (Fin d → ℚ)} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i (j : Fin d) ↦ (v i j : ℝ)) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨a, ha⟩ := exists_dual_vectors_of_linearIndependent hv
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcj : ∀ j : Fin d, ∑ i' : ι, c i' * (v i' j : ℝ) = 0 := by
    intro j
    simpa [Finset.sum_apply] using congr_fun hc j
  have ha_real : ∀ i' : ι,
      ∑ j : Fin d, (v i' j : ℝ) * (a i j : ℝ) = if i' = i then (1 : ℝ) else 0 := by
    intro i'
    have hq := congr_arg (Rat.cast : ℚ → ℝ) (ha i i')
    rw [Rat.cast_sum] at hq
    simp only [Rat.cast_mul] at hq
    rw [hq]
    split_ifs <;> simp
  have hstep1 : c i = ∑ i' : ι, c i' * (∑ j : Fin d, (v i' j : ℝ) * (a i j : ℝ)) := by
    simp [ha_real]
  have hstep2 :
      ∑ i' : ι, c i' * (∑ j : Fin d, (v i' j : ℝ) * (a i j : ℝ)) =
        ∑ j : Fin d, (∑ i' : ι, c i' * (v i' j : ℝ)) * (a i j : ℝ) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hstep1, hstep2]
  simp [hcj]

/-- The real span of an integer subset $E \subseteq \mathbb{Z}^d$ in $\mathbb{R}^d$ has the same
dimension as its rational span in $\mathbb{Q}^d$. -/
theorem finrank_span_real_eq_finrank_span_rat {d : ℕ} (E : Set (Fin d → ℤ)) :
    Module.finrank ℝ (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E)) =
      Module.finrank ℚ (Submodule.span ℚ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℚ)) '' E)) := by
  let E_ℚ : Set (Fin d → ℚ) := (fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℚ)) '' E
  let E_ℝ : Set (Fin d → ℝ) := (fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E
  let W_ℚ : Submodule ℚ (Fin d → ℚ) := Submodule.span ℚ E_ℚ
  let W_ℝ : Submodule ℝ (Fin d → ℝ) := Submodule.span ℝ E_ℝ
  let k := Module.finrank ℚ W_ℚ
  let b := Module.finBasis ℚ W_ℚ
  let v : Fin k → (Fin d → ℚ) := fun i ↦ (b i : Fin d → ℚ)
  let v_ℝ : Fin k → (Fin d → ℝ) := fun i j ↦ (v i j : ℝ)
  have hv_li_ℚ : LinearIndependent ℚ v :=
    b.linearIndependent.map' W_ℚ.subtype W_ℚ.ker_subtype
  have hv_li_ℝ : LinearIndependent ℝ v_ℝ := linearIndependent_real_of_rat hv_li_ℚ
  let S : Submodule ℚ (Fin d → ℚ) :=
    { carrier := {w : Fin d → ℚ | (fun j : Fin d ↦ (w j : ℝ)) ∈ W_ℝ}
      zero_mem' := by
        change (fun j : Fin d ↦ (((0 : Fin d → ℚ) j : ℚ) : ℝ)) ∈ W_ℝ
        have h0 : (fun j : Fin d ↦ (((0 : Fin d → ℚ) j : ℚ) : ℝ)) = 0 := by
          ext j
          simp
        rw [h0]
        exact W_ℝ.zero_mem
      add_mem' := by
        intro x y hx hy
        change (fun j : Fin d ↦ (((x + y) j : ℚ) : ℝ)) ∈ W_ℝ
        have hadd :
            (fun j : Fin d ↦ (((x + y) j : ℚ) : ℝ)) =
              (fun j ↦ (x j : ℝ)) + (fun j ↦ (y j : ℝ)) := by
          ext j
          simp
        rw [hadd]
        exact W_ℝ.add_mem hx hy
      smul_mem' := by
        intro c x hx
        change (fun j : Fin d ↦ (((c • x) j : ℚ) : ℝ)) ∈ W_ℝ
        have hsmul :
            (fun j : Fin d ↦ (((c • x) j : ℚ) : ℝ)) =
              (c : ℝ) • (fun j ↦ (x j : ℝ)) := by
          ext j
          simp
        rw [hsmul]
        exact W_ℝ.smul_mem (c : ℝ) hx }
  have hW_ℚ_le_S : W_ℚ ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    change (fun j : Fin d ↦ ((u j : ℚ) : ℝ)) ∈ W_ℝ
    simp only [Rat.cast_intCast]
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  have hv_mem : ∀ i : Fin k, v_ℝ i ∈ W_ℝ := fun i ↦ hW_ℚ_le_S (b i).property
  have hW_ℝ_eq : W_ℝ = Submodule.span ℝ (Set.range v_ℝ) := by
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, hu, rfl⟩
      let u_ℚ : W_ℚ := ⟨fun j ↦ (u j : ℚ), Submodule.subset_span ⟨u, hu, rfl⟩⟩
      have hrepr : ((∑ i : Fin k, (b.repr u_ℚ) i • b i : W_ℚ) : Fin d → ℚ) = (u_ℚ : Fin d → ℚ) :=
        congr_arg Subtype.val (b.sum_repr u_ℚ)
      have hu_eq :
          (fun j : Fin d ↦ (u j : ℝ)) = ∑ i : Fin k, (b.repr u_ℚ i : ℝ) • v_ℝ i := by
        ext j
        have hrepr_j := congr_fun hrepr j
        rw [Submodule.coe_sum] at hrepr_j
        simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
          at hrepr_j ⊢
        have hcast := congr_arg (Rat.cast : ℚ → ℝ) hrepr_j.symm
        simpa [u_ℚ, v_ℝ, v] using hcast
      change (fun j : Fin d ↦ (u j : ℝ)) ∈ Submodule.span ℝ (Set.range v_ℝ)
      rw [hu_eq]
      refine Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hv_mem i
  change Module.finrank ℝ W_ℝ = k
  rw [hW_ℝ_eq, finrank_span_eq_card hv_li_ℝ, Fintype.card_fin]

/-- Over any field $K$, the orthogonal complement `Submodule.intOrthogonal K E` of an integer subset
$E \subseteq \mathbb{Z}^d$ has dimension $d - \dim_K \mathrm{span}_K(E)$. -/
theorem finrank_intOrthogonal_field (K : Type*) [Field K] {d : ℕ} (E : Set (Fin d → ℤ)) :
    Module.finrank K (intOrthogonal K E) =
      d - Module.finrank K
        (Submodule.span K ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : K)) '' E)) := by
  classical
  let E_K : Set (Fin d → K) := (fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : K)) '' E
  let W_K : Submodule K (Fin d → K) := Submodule.span K E_K
  let k := Module.finrank K W_K
  let b := Module.finBasis K W_K
  let v : Fin k → (Fin d → K) := fun i ↦ (b i : Fin d → K)
  have hv_li : LinearIndependent K v :=
    b.linearIndependent.map' W_K.subtype W_K.ker_subtype
  let T : (Fin d → K) →ₗ[K] (Fin k → K) :=
    { toFun := fun x i ↦ ∑ j : Fin d, v i j * x j
      map_add' := fun x y ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  have hker : LinearMap.ker T = intOrthogonal K E := by
    ext x
    rw [LinearMap.mem_ker, mem_intOrthogonal_iff]
    constructor
    · intro hx u hu
      let u_K : W_K := ⟨fun j ↦ (u j : K), Submodule.subset_span ⟨u, hu, rfl⟩⟩
      have hrepr : ((∑ i : Fin k, (b.repr u_K) i • b i : W_K) : Fin d → K) = (u_K : Fin d → K) :=
        congr_arg Subtype.val (b.sum_repr u_K)
      have hu_eq : ∀ j : Fin d, (u j : K) = ∑ i : Fin k, b.repr u_K i * v i j := by
        intro j
        have hrepr_j := congr_fun hrepr j
        rw [Submodule.coe_sum] at hrepr_j
        simp only [Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
          at hrepr_j
        exact hrepr_j.symm
      calc
        ∑ j : Fin d, (u j : K) * x j
          = ∑ j : Fin d, (∑ i : Fin k, b.repr u_K i * v i j) * x j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [hu_eq j]
        _ = ∑ i : Fin k, b.repr u_K i * (∑ j : Fin d, v i j * x j) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hxi : ∑ j : Fin d, v i j * x j = 0 := congr_fun hx i
            rw [hxi, mul_zero]
    · intro hx
      let Sx : Submodule K (Fin d → K) :=
        { carrier := {w : Fin d → K | ∑ j : Fin d, w j * x j = 0}
          zero_mem' := by simp
          add_mem' := by
            intro w₁ w₂ hw₁ hw₂
            change ∑ j : Fin d, (w₁ j + w₂ j) * x j = 0
            simp only [add_mul, Finset.sum_add_distrib]
            rw [hw₁, hw₂, add_zero]
          smul_mem' := by
            intro c w hw
            change ∑ j : Fin d, (c * w j) * x j = 0
            simp only [mul_assoc, ← Finset.mul_sum]
            rw [hw, mul_zero] }
      have hW_le_Sx : W_K ≤ Sx := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hx u hu
      ext i
      exact hW_le_Sx (b i).property
  have hrange : LinearMap.range T = ⊤ := by
    obtain ⟨a, ha⟩ := exists_dual_vectors_of_linearIndependent hv_li
    rw [eq_top_iff]
    intro y _
    refine ⟨∑ i : Fin k, y i • a i, ?_⟩
    ext i'
    change ∑ j : Fin d, v i' j * (∑ i : Fin k, y i • a i) j = y i'
    calc
      ∑ j : Fin d, v i' j * (∑ i : Fin k, y i • a i) j
        = ∑ i : Fin k, y i * (∑ j : Fin d, v i' j * a i j) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← mul_assoc, mul_comm (v i' _)]
          exact Finset.sum_comm
      _ = y i' := by
          rw [Finset.sum_eq_single i']
          · simp [ha]
          · intro i _ hii'
            simp [ha, Ne.symm hii']
          · intro hi'
            exact False.elim (hi' (Finset.mem_univ i'))
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, hker, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  change Module.finrank K (intOrthogonal K E) = d - k
  omega

/-- The real orthogonal complement `Submodule.intOrthogonal ℝ E` of an integer subset
$E \subseteq \mathbb{Z}^d$ has dimension $d - \dim_{\mathbb{R}} \mathrm{span}_{\mathbb{R}}(E)$. -/
theorem finrank_intOrthogonal_real {d : ℕ} (E : Set (Fin d → ℤ)) :
    Module.finrank ℝ (intOrthogonal ℝ E) =
      d - Module.finrank ℝ
        (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E)) :=
  finrank_intOrthogonal_field ℝ E

/-- If $E \subseteq \mathbb{Z}^d$ has real span dimension $k$, then there exist $d - k$ integer
vectors $p : \mathrm{Fin}\, (d - k) \to (\mathrm{Fin}\, d \to \mathbb{Z})$ whose real casts are
$\mathbb{R}$-linearly independent and that are orthogonal to every $v \in E$. -/
theorem exists_int_orthogonal_family_of_finrank_span_eq {d k : ℕ} (E : Set (Fin d → ℤ))
    (hk : Module.finrank ℝ
      (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E)) = k) :
    ∃ p : Fin (d - k) → (Fin d → ℤ),
      LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
        ∀ i : Fin (d - k), ∀ v ∈ E, ∑ j : Fin d, v j * p i j = 0 := by
  have hk_rat :
      Module.finrank ℚ
        (Submodule.span ℚ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℚ)) '' E)) = k := by
    rw [← finrank_span_real_eq_finrank_span_rat, hk]
  have horth_rat : Module.finrank ℚ (intOrthogonal ℚ E) = d - k := by
    rw [finrank_intOrthogonal_field ℚ E, hk_rat]
  let b := (Module.finBasis ℚ (intOrthogonal ℚ E)).reindex (finCongr horth_rat)
  let u : Fin (d - k) → (Fin d → ℚ) := fun i ↦ (b i : Fin d → ℚ)
  have hu_li : LinearIndependent ℚ u :=
    b.linearIndependent.map' (intOrthogonal ℚ E).subtype (intOrthogonal ℚ E).ker_subtype
  have hu_orth : ∀ i : Fin (d - k), ∀ v ∈ E, ∑ j : Fin d, (v j : ℚ) * u i j = 0 :=
    fun i ↦ mem_intOrthogonal_iff.mp (b i).property
  choose q hq_pos p hp using fun i : Fin (d - k) ↦ Rat.exists_int_vec_mul_den (u i)
  refine ⟨p, ?_, ?_⟩
  · have hp_li_rat : LinearIndependent ℚ (fun i (j : Fin d) ↦ (p i j : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hu_comb : ∑ i' : Fin (d - k), (c i' * (q i' : ℚ)) • u i' = 0 := by
        ext j
        have hcj := congr_fun hc j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj ⊢
        rw [← hcj]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [hp i' j, mul_assoc]
      have hci := Fintype.linearIndependent_iff.mp hu_li (fun i' ↦ c i' * (q i' : ℚ)) hu_comb i
      have hq_ne : (q i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp (hq_pos i))
      exact (mul_eq_zero.mp hci).resolve_right hq_ne
    have hp_li_real := linearIndependent_real_of_rat hp_li_rat
    simpa using hp_li_real
  · intro i v hv
    have hcast : ((∑ j : Fin d, v j * p i j : ℤ) : ℚ) = 0 := by
      push_cast
      have hfactor :
          ∑ j : Fin d, (v j : ℚ) * (p i j : ℚ) =
            (q i : ℚ) * ∑ j : Fin d, (v j : ℚ) * u i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hp i j]
        ring
      rw [hfactor, hu_orth i v hv, mul_zero]
    exact Int.cast_eq_zero.mp hcast

/-- For any subset $E \subseteq \mathbb{Z}^d$ with real span dimension $k$, the real orthogonal
complement `Submodule.intOrthogonal ℝ E` has dimension $d - k$ and admits a family of $d - k$
integer vectors whose real casts are $\mathbb{R}$-linearly independent and orthogonal to $E$. -/
theorem exists_int_orthogonal_family_of_int_set {d : ℕ} (E : Set (Fin d → ℤ)) :
    let k := Module.finrank ℝ
      (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E))
    Module.finrank ℝ (intOrthogonal ℝ E) = d - k ∧
      ∃ p : Fin (d - k) → (Fin d → ℤ),
        LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
          ∀ i : Fin (d - k), ∀ v ∈ E, ∑ j : Fin d, v j * p i j = 0 :=
  ⟨finrank_intOrthogonal_real E, exists_int_orthogonal_family_of_finrank_span_eq E rfl⟩

/-- If $E \subseteq \mathbb{Z}^d$ has full real span dimension $d$, and a real vector
$t \in \mathbb{R}^d$ has integer inner product $\sum_j v_j t_j \in \mathbb{Z}$ with every
$v \in E$, then every coordinate $t_j$ is rational with a common positive denominator $q \ge 1$. -/
theorem exists_int_div_of_finrank_span_eq {d : ℕ} {E : Set (Fin d → ℤ)}
    (hE : Module.finrank ℝ
      (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E)) = d)
    {t : Fin d → ℝ} (ht : ∀ v ∈ E, ∃ k : ℤ, ∑ j : Fin d, (v j : ℝ) * t j = (k : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ p : Fin d → ℤ, ∀ j : Fin d, t j = (p j : ℝ) / (q : ℝ) := by
  have hE_rat :
      Module.finrank ℚ
        (Submodule.span ℚ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℚ)) '' E)) = d := by
    rw [← finrank_span_real_eq_finrank_span_rat, hE]
  have htop :
      Submodule.span ℚ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℚ)) '' E) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hE_rat, Module.finrank_fin_fun]
  let S : Submodule ℚ (Fin d → ℚ) :=
    { carrier := {w : Fin d → ℚ | ∃ q : ℚ, ∑ j : Fin d, (w j : ℝ) * t j = (q : ℝ)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro w₁ w₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        refine ⟨q₁ + q₂, ?_⟩
        simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, hq₁, hq₂]
      smul_mem' := by
        rintro c w ⟨q, hq⟩
        refine ⟨c * q, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hq] }
  have htop_le : (⊤ : Submodule ℚ (Fin d → ℚ)) ≤ S := by
    rw [← htop]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, hk⟩ := ht v hv
    refine ⟨(k : ℚ), ?_⟩
    simpa using hk
  have hcoord : ∀ j : Fin d, ∃ u : ℚ, t j = (u : ℝ) := by
    intro j
    obtain ⟨u, hu⟩ := htop_le (Submodule.mem_top : Pi.single j (1 : ℚ) ∈ ⊤)
    refine ⟨u, ?_⟩
    rw [← hu, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [Pi.single_eq_of_ne hlj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  choose u hu using hcoord
  obtain ⟨q, hq, p, hp⟩ := Rat.exists_int_vec_mul_den u
  refine ⟨q, hq, p, fun j ↦ ?_⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hq)
  have hp_real : (p j : ℝ) = (q : ℝ) * (u j : ℝ) := by
    exact_mod_cast hp j
  rw [hu j, hp_real, mul_div_cancel_left₀ _ hq_ne]

/-- If $E \subseteq \mathbb{Z}^d$ has full real span dimension $d$ and $k : E \to \mathbb{Z}$
satisfies $\sum_j v_j t_j = k(v)$ for all $v \in E$, then $t$ is a rational vector with a common
positive denominator $q \ge 1$. -/
theorem exists_int_div_of_orthogonal_last_one {d : ℕ} {E : Set (Fin d → ℤ)}
    (hE : Module.finrank ℝ
      (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E)) = d)
    {t : Fin d → ℝ} (k : E → ℤ)
    (ht : ∀ v : E, ∑ j : Fin d, (v.val j : ℝ) * t j = (k v : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ p : Fin d → ℤ, ∀ j : Fin d, t j = (p j : ℝ) / (q : ℝ) :=
  exists_int_div_of_finrank_span_eq hE fun v hv ↦ ⟨k ⟨v, hv⟩, ht ⟨v, hv⟩⟩

end Submodule

namespace Matrix

/-- For any integer matrix $M \in \mathbb{Z}^{m \times d}$ whose real right kernel has dimension
$r$, there exist $r$ integer vectors $p : \mathrm{Fin}\, r \to (\mathrm{Fin}\, d \to \mathbb{Z})$
whose real casts are $\mathbb{R}$-linearly independent and that satisfy $M p_i = 0$ for all $i$. -/
theorem exists_int_basis_ker_of_int {m d r : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
    (hr : Module.finrank ℝ (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin) = r) :
    ∃ p : Fin r → (Fin d → ℤ),
      LinearIndependent ℝ (fun (i : Fin r) (j : Fin d) ↦ (p i j : ℝ)) ∧
        ∀ i : Fin r, M.mulVec (p i) = 0 := by
  let E : Set (Fin d → ℤ) := Set.range M
  have hker_eq :
      LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin = Submodule.intOrthogonal ℝ E := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_intOrthogonal_iff]
    constructor
    · rintro hx _ ⟨a, rfl⟩
      simpa [Matrix.mulVec, dotProduct] using congr_fun hx a
    · intro hx
      ext a
      simpa [Matrix.mulVec, dotProduct] using hx (M a) ⟨a, rfl⟩
  let k := Module.finrank ℝ
    (Submodule.span ℝ ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' E))
  have hr_eq : d - k = r := by
    rw [← Submodule.finrank_intOrthogonal_real E, ← hker_eq, hr]
  obtain ⟨p₀, hp₀_li, hp₀_orth⟩ :=
    Submodule.exists_int_orthogonal_family_of_finrank_span_eq E (k := k) rfl
  refine ⟨p₀ ∘ (finCongr hr_eq).symm, ?_, ?_⟩
  · exact hp₀_li.comp (finCongr hr_eq).symm (Equiv.injective _)
  · intro i
    ext a
    simpa [Matrix.mulVec, dotProduct] using hp₀_orth ((finCongr hr_eq).symm i) (M a) ⟨a, rfl⟩

/-- If an integer matrix $M \in \mathbb{Z}^{m \times d}$ annihilates a nonzero real vector
$x \in \mathbb{R}^d \setminus \{0\}$, then it annihilates a nonzero integer vector
$p \in \mathbb{Z}^d \setminus \{0\}$. -/
theorem exists_ne_zero_int_mulVec_eq_zero {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℤ)
    {x : Fin d → ℝ} (hx : x ≠ 0)
    (hMx : (M.map (Int.cast : ℤ → ℝ)).mulVec x = 0) :
    ∃ p : Fin d → ℤ, p ≠ 0 ∧ M.mulVec p = 0 := by
  let K := LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin
  have hxK : x ∈ K := hMx
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hxK
    exact hx hxK
  have hpos : 0 < Module.finrank ℝ K :=
    Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hK_ne_bot)
  obtain ⟨p, hp_li, hp_ker⟩ := exists_int_basis_ker_of_int M (r := Module.finrank ℝ K) rfl
  let i₀ : Fin (Module.finrank ℝ K) := ⟨0, hpos⟩
  refine ⟨p i₀, ?_, hp_ker i₀⟩
  intro hp0
  have hcast0 : (fun j : Fin d ↦ (p i₀ j : ℝ)) = 0 := by
    ext j
    simp [hp0]
  exact hp_li.ne_zero i₀ hcast0

end Matrix

namespace MvPowerSeries

/-- If a $d$-variate formal power series $B$ has support rank $k$, then there exist $d - k$
integer vectors $p : \mathrm{Fin}\, (d - k) \to (\mathrm{Fin}\, d \to \mathbb{Z})$ with
$\mathbb{R}$-linearly independent real casts and $d - k$ integers
$r : \mathrm{Fin}\, (d - k) \to \mathbb{Z}$ such that $\sum_j n_j p_{i, j} = r_i$ for all
$n \in \mathrm{supp}(B)$. -/
theorem exists_int_orthogonal_of_supportRank {d k : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} (hk : B.supportRank = k) :
    ∃ (p : Fin (d - k) → (Fin d → ℤ)) (r : Fin (d - k) → ℤ),
      LinearIndependent ℝ (fun (i : Fin (d - k)) (j : Fin d) ↦ (p i j : ℝ)) ∧
        ∀ i : Fin (d - k), ∀ n ∈ B.coeffSupport, ∑ j : Fin d, (n j : ℤ) * p i j = r i := by
  have hk_span :
      Module.finrank ℝ
        (Submodule.span ℝ
          ((fun (v : Fin d → ℤ) (j : Fin d) ↦ (v j : ℝ)) '' B.diffSupport)) = k := by
    rwa [← diffSupportSpan_def, ← supportRank_def]
  obtain ⟨p, hp_li, hp_orth⟩ :=
    Submodule.exists_int_orthogonal_family_of_finrank_span_eq B.diffSupport hk_span
  by_cases hB : B = 0
  · refine ⟨p, fun _ ↦ 0, hp_li, fun _ n hn ↦ ?_⟩
    rw [hB, coeffSupport_zero] at hn
    exact False.elim hn
  · obtain ⟨m₀, hm₀⟩ := coeffSupport_nonempty_iff.mpr hB
    refine ⟨p, fun i ↦ ∑ j : Fin d, (m₀ j : ℤ) * p i j, hp_li, fun i n hn ↦ ?_⟩
    have hdiff : (fun j : Fin d ↦ (n j : ℤ) - (m₀ j : ℤ)) ∈ B.diffSupport := by
      rw [mem_diffSupport_iff]
      exact ⟨n, hn, m₀, hm₀, rfl⟩
    have hzero := hp_orth i _ hdiff
    have hsub :
        ∑ j : Fin d, ((n j : ℤ) - (m₀ j : ℤ)) * p i j =
          (∑ j : Fin d, (n j : ℤ) * p i j) - ∑ j : Fin d, (m₀ j : ℤ) * p i j := by
      simp [sub_mul, Finset.sum_sub_distrib]
    linarith

/-- If there exist $m$ integer vectors $p : \mathrm{Fin}\, m \to (\mathrm{Fin}\, d \to \mathbb{Z})$
with $\mathbb{R}$-linearly independent real casts and integers $r : \mathrm{Fin}\, m \to \mathbb{Z}$
such that $\sum_j n_j p_{i, j} = r_i$ for all $n \in \mathrm{supp}(B)$, then
$\mathrm{rank}(B) \le d - m$. -/
theorem supportRank_le_of_int_orthogonal {d m : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin m → (Fin d → ℤ)} {r : Fin m → ℤ}
    (hp : LinearIndependent ℝ (fun (i : Fin m) (j : Fin d) ↦ (p i j : ℝ)))
    (hr : ∀ i : Fin m, ∀ n ∈ B.coeffSupport, ∑ j : Fin d, (n j : ℤ) * p i j = r i) :
    B.supportRank ≤ d - m := by
  have hp_mem :
      ∀ i : Fin m, (fun j : Fin d ↦ (p i j : ℝ)) ∈ Submodule.intOrthogonal ℝ B.diffSupport := by
    intro i
    rw [Submodule.mem_intOrthogonal_iff]
    intro v hv
    rw [mem_diffSupport_iff] at hv
    rcases hv with ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    have hdiff : ∑ j : Fin d, ((n₁ j : ℤ) - (n₂ j : ℤ)) * p i j = 0 := by
      have h1 := hr i n₁ hn₁
      have h2 := hr i n₂ hn₂
      have hsub :
          ∑ j : Fin d, ((n₁ j : ℤ) - (n₂ j : ℤ)) * p i j =
            (∑ j : Fin d, (n₁ j : ℤ) * p i j) - ∑ j : Fin d, (n₂ j : ℤ) * p i j := by
        simp [sub_mul, Finset.sum_sub_distrib]
      linarith
    exact_mod_cast hdiff
  let p_sub : Fin m → Submodule.intOrthogonal ℝ B.diffSupport :=
    fun i ↦ ⟨fun j ↦ (p i j : ℝ), hp_mem i⟩
  have hp_sub_li : LinearIndependent ℝ p_sub :=
    LinearIndependent.of_comp (Submodule.intOrthogonal ℝ B.diffSupport).subtype hp
  have hm_le : m ≤ Module.finrank ℝ (Submodule.intOrthogonal ℝ B.diffSupport) := by
    simpa using hp_sub_li.fintype_card_le_finrank
  rw [Submodule.finrank_intOrthogonal_real, ← diffSupportSpan_def, ← supportRank_def] at hm_le
  have hle : B.supportRank ≤ d := B.supportRank_le
  omega

/-- If a $d$-variate formal power series $B$ has subsingleton coefficient support, then its support
rank is $0$. -/
theorem supportRank_eq_zero_of_subsingleton_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} (hB : B.coeffSupport.Subsingleton) :
    B.supportRank = 0 := by
  have hspan : B.diffSupportSpan = ⊥ := by
    rw [diffSupportSpan_def, Submodule.span_eq_bot]
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_diffSupport_iff] at hv
    rcases hv with ⟨n₁, hn₁, n₂, hn₂, rfl⟩
    have heq : n₁ = n₂ := hB hn₁ hn₂
    subst heq
    ext j
    simp
  rw [supportRank_def, hspan, finrank_bot]

/-- For $d > 0$, no $d$-variate formal power series with subsingleton coefficient support (in
particular, no single monomial) can have full support rank. -/
theorem not_hasFullRank_of_subsingleton_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    (hd : 0 < d) {B : MvPowerSeries (Fin d) R} (hB : B.coeffSupport.Subsingleton) :
    ¬ B.HasFullRank := by
  rw [hasFullRank_iff, supportRank_eq_zero_of_subsingleton_coeffSupport hB]
  exact hd.ne

/-- If a $d$-variate formal power series $B$ has full support rank and a real vector
$t \in \mathbb{R}^d$ has integer inner product $\sum_j v_j t_j \in \mathbb{Z}$ with every
$v \in \Delta(S_B)$, then every coordinate $t_j$ is rational with a common positive denominator
$q \ge 1$. -/
theorem exists_int_div_of_hasFullRank {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} (hB : B.HasFullRank)
    {t : Fin d → ℝ}
    (ht : ∀ v ∈ B.diffSupport, ∃ k : ℤ, ∑ j : Fin d, (v j : ℝ) * t j = (k : ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ p : Fin d → ℤ, ∀ j : Fin d, t j = (p j : ℝ) / (q : ℝ) := by
  rw [hasFullRank_iff, supportRank_def, diffSupportSpan_def] at hB
  exact Submodule.exists_int_div_of_finrank_span_eq hB ht

/-- If $\sum_\ell p_\ell n_\ell = r$ for every $n \in \mathrm{supp}(B)$, then $[z^n] B(z) = 0$
whenever $\sum_\ell p_\ell n_\ell \neq r$. -/
theorem coeff_eq_zero_of_sum_ne {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin d → ℤ} {r : ℤ}
    (h : ∀ m ∈ B.coeffSupport, ∑ l : Fin d, p l * (m l : ℤ) = r)
    {n : Fin d →₀ ℕ} (hne : ∑ l : Fin d, p l * (n l : ℤ) ≠ r) :
    MvPowerSeries.coeff n B = 0 := by
  by_contra hcoeff
  exact hne (h n (mem_coeffSupport_iff.mpr hcoeff))

/-- If $\sum_\ell p_\ell m_\ell = r$ for every $m \in \mathrm{supp}(B)$, then for any
$n \in \mathrm{supp}(B)$ and any coordinate $j$, the product $n_j p_j$ is uniquely determined by
the remaining coordinates via $n_j p_j = r - \sum_{\ell \neq j} p_\ell n_\ell$. -/
theorem coord_eq_of_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin d → ℤ} {r : ℤ}
    (h : ∀ m ∈ B.coeffSupport, ∑ l : Fin d, p l * (m l : ℤ) = r)
    {n : Fin d →₀ ℕ} (hn : n ∈ B.coeffSupport) (j : Fin d) :
    (n j : ℤ) * p j = r - ∑ l ∈ Finset.univ.erase j, p l * (n l : ℤ) := by
  have hsum := h n hn
  have hsplit :
      ∑ l : Fin d, p l * (n l : ℤ) =
        p j * (n j : ℤ) + ∑ l ∈ Finset.univ.erase j, p l * (n l : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  linarith

/-- If $\sum_\ell p_\ell m_\ell = r$ for every $m \in \mathrm{supp}(B)$ and $p_j \neq 0$, then for
any $n \in \mathrm{supp}(B)$, the $j$-th coordinate $n_j$ equals
$\bigl(r - \sum_{\ell \neq j} p_\ell n_\ell\bigr) / p_j$. -/
theorem coord_eq_div_of_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin d → ℤ} {r : ℤ}
    (h : ∀ m ∈ B.coeffSupport, ∑ l : Fin d, p l * (m l : ℤ) = r)
    {n : Fin d →₀ ℕ} (hn : n ∈ B.coeffSupport) {j : Fin d} (hp : p j ≠ 0) :
    (n j : ℤ) = (r - ∑ l ∈ Finset.univ.erase j, p l * (n l : ℤ)) / p j := by
  rw [← coord_eq_of_mem_coeffSupport h hn j, Int.mul_ediv_cancel _ hp]

/-- If $\sum_\ell p_\ell m_\ell \in r + q \mathbb{N}$ for every $m \in \mathrm{supp}(B)$, then
$[z^n] B(z) = 0$ whenever $q \nmid \bigl(\sum_\ell p_\ell n_\ell - r\bigr)$ or
$\sum_\ell p_\ell n_\ell < r$. -/
theorem coeff_eq_zero_of_not_dvd_of_forall_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {p : Fin d → ℕ} {r q : ℕ}
    (h : ∀ m ∈ B.coeffSupport, ∃ k : ℕ, (∑ l : Fin d, p l * m l) = r + q * k)
    {n : Fin d →₀ ℕ}
    (hn : ¬ (q ∣ (∑ l : Fin d, p l * n l - r)) ∨ (∑ l : Fin d, p l * n l) < r) :
    MvPowerSeries.coeff n B = 0 := by
  by_contra hcoeff
  obtain ⟨k, hk⟩ := h n (mem_coeffSupport_iff.mpr hcoeff)
  rcases hn with hndvd | hlt
  · apply hndvd
    refine ⟨k, ?_⟩
    omega
  · omega

/-- Coordinate-basis criterion for full support rank: if $\mathrm{supp}(B)$ contains a translated
coordinate frame $\{m_0, m_0 + e_1, \dots, m_0 + e_d\}$, then $B$ has full support rank. -/
theorem hasFullRank_of_translate_basis_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {m₀ : Fin d →₀ ℕ}
    (hm₀ : m₀ ∈ B.coeffSupport)
    (he : ∀ j : Fin d, m₀ + Finsupp.single j 1 ∈ B.coeffSupport) :
    B.HasFullRank := by
  rw [hasFullRank_iff_diffSupportSpan_eq_top, eq_top_iff]
  intro x _
  have hdecomp : x = ∑ j : Fin d, x j • (Pi.single j (1 : ℝ) : Fin d → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp]
  refine B.diffSupportSpan.sum_mem fun j _ ↦ B.diffSupportSpan.smul_mem (x j) ?_
  rw [diffSupportSpan_def]
  apply Submodule.subset_span
  refine ⟨Pi.single j (1 : ℤ), ?_, ?_⟩
  · rw [mem_diffSupport_iff]
    refine ⟨m₀ + Finsupp.single j 1, he j, m₀, hm₀, ?_⟩
    ext l
    simp [Pi.single_apply, Finsupp.single_apply, eq_comm]
  · ext l
    simp [Pi.single_apply]

/-- Coordinate-basis criterion for aperiodicity: if $\mathrm{supp}(B)$ contains a translated
coordinate frame $\{m_0, m_0 + e_1, \dots, m_0 + e_d\}$, then $B$ is aperiodic. -/
theorem isAperiodic_of_translate_basis_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R} {m₀ : Fin d →₀ ℕ}
    (hm₀ : m₀ ∈ B.coeffSupport)
    (he : ∀ j : Fin d, m₀ + Finsupp.single j 1 ∈ B.coeffSupport) :
    B.IsAperiodic := by
  rw [isAperiodic_def]
  intro q _ hqper
  rw [isQPeriodic_def] at hqper
  rcases hqper with ⟨p, r, ⟨j, hndvd⟩, hper⟩
  obtain ⟨k₀, hk₀⟩ := hper m₀ hm₀
  obtain ⟨k₁, hk₁⟩ := hper (m₀ + Finsupp.single j 1) (he j)
  have hsum :
      (∑ l : Fin d, p l * (m₀ + Finsupp.single j 1 : Fin d →₀ ℕ) l) =
        (∑ l : Fin d, p l * m₀ l) + p j := by
    have hadd :
        ∀ l : Fin d,
          p l * (m₀ + Finsupp.single j 1 : Fin d →₀ ℕ) l =
            p l * m₀ l + p l * (Finsupp.single j 1 : Fin d →₀ ℕ) l :=
      fun l ↦ Nat.left_distrib (p l) (m₀ l) _
    simp_rw [hadd, Finset.sum_add_distrib]
    simp [Finsupp.single_apply]
  apply hndvd
  refine ⟨k₁ - k₀, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- If $\mathrm{supp}(B)$ contains the origin $0$ and all standard basis vectors
$e_1, \dots, e_d$, then $B$ has full support rank. -/
theorem hasFullRank_of_zero_and_single_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R}
    (h0 : (0 : Fin d →₀ ℕ) ∈ B.coeffSupport)
    (he : ∀ j : Fin d, Finsupp.single j 1 ∈ B.coeffSupport) :
    B.HasFullRank :=
  hasFullRank_of_translate_basis_mem_coeffSupport h0 fun j ↦ by
    simpa using he j

/-- If $\mathrm{supp}(B)$ contains the origin $0$ and all standard basis vectors
$e_1, \dots, e_d$, then $B$ is aperiodic. -/
theorem isAperiodic_of_zero_and_single_mem_coeffSupport {d : ℕ} {R : Type*} [Semiring R]
    {B : MvPowerSeries (Fin d) R}
    (h0 : (0 : Fin d →₀ ℕ) ∈ B.coeffSupport)
    (he : ∀ j : Fin d, Finsupp.single j 1 ∈ B.coeffSupport) :
    B.IsAperiodic :=
  isAperiodic_of_translate_basis_mem_coeffSupport h0 fun j ↦ by
    simpa using he j

/-- Cumulative box-sum identity: the coefficient of $z^L$ in
$B(z) \prod_{j=1}^d (1 - z_j)^{-1}$ equals $\sum_{l \le L} [z^l] B(z)$. -/
theorem coeff_divProdOneSub {d : ℕ} {R : Type*} [Semiring R]
    (B : MvPowerSeries (Fin d) R) (L : Fin d →₀ ℕ) :
    MvPowerSeries.coeff L B.divProdOneSub =
      ∑ l ∈ Finset.Iic L, MvPowerSeries.coeff l B := by
  classical
  rw [divProdOneSub_def, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_Iic]
    have hadd : p.1 + p.2 = L := Finset.mem_antidiagonal.mp hp
    rw [← hadd]
    exact le_self_add
  · intro p₁ hp₁ p₂ hp₂ hfst
    have h1 : p₁.1 + p₁.2 = L := Finset.mem_antidiagonal.mp hp₁
    have h2 : p₂.1 + p₂.2 = L := Finset.mem_antidiagonal.mp hp₂
    ext : 1
    · exact hfst
    · calc
        p₁.2 = p₁.1 + p₁.2 - p₁.1 := (add_tsub_cancel_left p₁.1 p₁.2).symm
        _ = L - p₂.1 := by rw [h1, hfst]
        _ = p₂.1 + p₂.2 - p₂.1 := by rw [h2]
        _ = p₂.2 := add_tsub_cancel_left p₂.1 p₂.2
  · intro l hl
    rw [Finset.mem_Iic] at hl
    refine ⟨(l, L - l), ?_, rfl⟩
    rw [Finset.mem_antidiagonal]
    exact add_tsub_cancel_of_le hl
  · intro p _
    rw [coeff_geomProdSeries, mul_one]

end MvPowerSeries
