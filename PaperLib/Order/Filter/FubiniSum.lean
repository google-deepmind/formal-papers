module

public import PaperLib.Order.Filter.RudinKeisler

/-!
# Fubini Sums and Fubini Products of Ultrafilters

This module develops dependent Fubini sums (`Ultrafilter.dfubiniSum`), Cartesian Fubini sums
(`Ultrafilter.fubiniSum`), and Fubini products (`Ultrafilter.fubiniProd`) of ultrafilters, together
with their eventual and membership characterizations, fiber congruence, coordinate projections,
Rudin–Keisler reducibility bounds, cofinite-filter refinement, above-diagonal triangle membership on
$\mathbb{N} \times \mathbb{N}$, non-injectivity of the second projection modulo $U \cdot W$, and
strict right Rudin–Keisler inequality $W <_{\mathrm{RK}} U \cdot W$ for nonprincipal $U$.

## Main declarations

- `Ultrafilter.dfubiniSum`, `Ultrafilter.fubiniSum`, `Ultrafilter.fubiniProd`: dependent Fubini
  sum on $\Sigma i,\;Y\;i$, Cartesian Fubini sum on $I \times J$, and Fubini product $U \cdot W$ on
  $I \times J$.
- `Ultrafilter.map_sigmaEquivProd_dfubiniSum`,
  `Ultrafilter.rudinKeislerEquiv_dfubiniSum_fubiniSum`: identification and Rudin–Keisler
  equivalence between constant-fiber dependent and Cartesian Fubini sums via
  `Equiv.sigmaEquivProd`.
- `Ultrafilter.prod_mem_fubiniProd_iff`, `Ultrafilter.pure_fubiniProd`,
  `Ultrafilter.fubiniProd_pure`: rectangle membership and principal-fiber formulas for Fubini
  products.
- `Ultrafilter.map_fst_dfubiniSum`, `Ultrafilter.map_fst_fubiniSum`,
  `Ultrafilter.map_fst_fubiniProd`, `Ultrafilter.map_snd_fubiniProd`,
  `Ultrafilter.rudinKeislerLe_dfubiniSum`, `Ultrafilter.rudinKeislerLe_fubiniSum`,
  `Ultrafilter.rudinKeislerLe_fubiniProd_left`, `Ultrafilter.rudinKeislerLe_fubiniProd_right`:
  coordinate pushforwards and Rudin–Keisler lower bounds.
- `Ultrafilter.dfubiniSum_le_cofinite_of_left`,
  `Ultrafilter.dfubiniSum_le_cofinite_of_eventually_right`,
  `Ultrafilter.fubiniSum_le_cofinite_of_left`,
  `Ultrafilter.fubiniSum_le_cofinite_of_eventually_right`,
  `Ultrafilter.fubiniProd_le_cofinite_left`, `Ultrafilter.fubiniProd_le_cofinite_right`:
  preservation of `Filter.cofinite` refinement under Fubini sums and products.
- `Ultrafilter.lt_mem_fubiniProd_of_le_cofinite`, `Ultrafilter.le_mem_fubiniProd_of_le_cofinite`:
  membership of strict and weak above-diagonal triangles in $U \cdot W$ on $\mathbb{N}^2$.
- `Ultrafilter.not_isInjMod_fubiniProd_snd`, `Ultrafilter.rudinKeislerLt_fubiniProd_right`:
  non-injectivity of `Prod.snd` modulo $U \cdot W$ and strict right Rudin–Keisler inequality
  $W <_{\mathrm{RK}} U \cdot W$ whenever $(U : \mathrm{Filter}\;I) \le \mathrm{Filter.cofinite}$.

## Source correspondence

- `def:fubini_sum_and_product`: `Ultrafilter.dfubiniSum`, `Ultrafilter.fubiniSum`,
  `Ultrafilter.fubiniProd`.
- `prop:fubini_sum_and_product_properties`: `Ultrafilter.dfubiniSum_congr`,
  `Ultrafilter.pure_dfubiniSum`, `Ultrafilter.fubiniSum_congr`,
  `Ultrafilter.map_sigmaEquivProd_dfubiniSum`, `Ultrafilter.map_sigmaEquivProd_symm_fubiniSum`,
  `Ultrafilter.rudinKeislerEquiv_dfubiniSum_fubiniSum`, `Ultrafilter.pure_fubiniSum`,
  `Ultrafilter.prod_mem_fubiniProd_iff`, `Ultrafilter.pure_fubiniProd`,
  `Ultrafilter.fubiniProd_pure`, `Ultrafilter.map_fst_dfubiniSum`,
  `Ultrafilter.map_fst_fubiniSum`, `Ultrafilter.map_fst_fubiniProd`,
  `Ultrafilter.map_snd_fubiniProd`, `Ultrafilter.rudinKeislerLe_dfubiniSum`,
  `Ultrafilter.rudinKeislerLe_fubiniSum`, `Ultrafilter.rudinKeislerLe_fubiniProd_left`,
  `Ultrafilter.rudinKeislerLe_fubiniProd_right`, `Ultrafilter.dfubiniSum_le_cofinite_of_left`,
  `Ultrafilter.dfubiniSum_le_cofinite_of_eventually_right`,
  `Ultrafilter.fubiniSum_le_cofinite_of_left`,
  `Ultrafilter.fubiniSum_le_cofinite_of_eventually_right`,
  `Ultrafilter.fubiniProd_le_cofinite_left`, `Ultrafilter.fubiniProd_le_cofinite_right`,
  `Ultrafilter.lt_mem_fubiniProd_of_le_cofinite`, `Ultrafilter.le_mem_fubiniProd_of_le_cofinite`,
  `Ultrafilter.not_isInjMod_fubiniProd_snd`, `Ultrafilter.rudinKeislerLt_fubiniProd_right`,
  `Ultrafilter.fubiniProd_hyperfilter_nat_le_cofinite`,
  `Ultrafilter.lt_mem_fubiniProd_hyperfilter_nat`,
  `Ultrafilter.not_lt_mem_fubiniProd_pure_zero_nat`,
  `Ultrafilter.isInjMod_pure_fubiniProd_snd`,
  `Ultrafilter.not_isInjMod_fubiniProd_hyperfilter_nat_snd`,
  `Ultrafilter.rudinKeislerLt_fubiniProd_hyperfilter_nat_right`,
  `Ultrafilter.not_rudinKeislerLt_pure_fubiniProd_right`.

## References

* David Victor Feldman, Alexander Wilce, *Maximal Filters in the Lattice of Partitions of an
  Infinite Set*, arXiv:2609.26201 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Ultrafilter

section FubiniSumAndProduct

variable {I J : Type*}

/-- The dependent Fubini sum $\sum_{i \in U} V_i$ of a dependent family of ultrafilters
$V : \forall i : I,\;\mathrm{Ultrafilter}\;(Y\;i)$ along an ultrafilter $U$ on $I$, constructed via
`Ultrafilter.bind` as an ultrafilter on the sigma type $\Sigma i : I,\;Y\;i$. -/
def dfubiniSum {Y : I → Type*} (U : Ultrafilter I) (V : ∀ i, Ultrafilter (Y i)) :
    Ultrafilter (Σ i, Y i) :=
  U.bind fun i ↦ (V i).map (Sigma.mk i)

/-- Definitional unfolding of `Ultrafilter.dfubiniSum` via `Ultrafilter.bind`. -/
lemma dfubiniSum_def {Y : I → Type*} (U : Ultrafilter I) (V : ∀ i, Ultrafilter (Y i)) :
    U.dfubiniSum V = U.bind (fun i ↦ (V i).map (Sigma.mk i)) :=
  rfl

/-- Membership characterization for the dependent Fubini sum `Ultrafilter.dfubiniSum`. -/
@[simp, grind =]
lemma mem_dfubiniSum_iff {Y : I → Type*} {U : Ultrafilter I} {V : ∀ i, Ultrafilter (Y i)}
    {S : Set (Σ i, Y i)} :
    S ∈ U.dfubiniSum V ↔ {i : I | {y : Y i | (⟨i, y⟩ : Σ i, Y i) ∈ S} ∈ V i} ∈ U :=
  Iff.rfl

/-- Coercing `U.dfubiniSum V` to `Filter` equals the filter bind along `U` of the pushed-forward
fiber filters `(V i).map (Sigma.mk i)`. -/
lemma coe_dfubiniSum {Y : I → Type*} (U : Ultrafilter I) (V : ∀ i, Ultrafilter (Y i)) :
    ((U.dfubiniSum V : Ultrafilter (Σ i, Y i)) : Filter (Σ i, Y i)) =
      Filter.bind (U : Filter I) (fun i ↦ Filter.map (Sigma.mk i) (V i : Filter (Y i))) :=
  rfl

/-- Eventuality characterization for the dependent Fubini sum `Ultrafilter.dfubiniSum`. -/
@[simp, grind =]
lemma eventually_dfubiniSum {Y : I → Type*} {U : Ultrafilter I} {V : ∀ i, Ultrafilter (Y i)}
    {p : (Σ i, Y i) → Prop} :
    (∀ᶠ x in (U.dfubiniSum V : Filter (Σ i, Y i)), p x) ↔
      ∀ᶠ i in (U : Filter I), ∀ᶠ y in (V i : Filter (Y i)), p ⟨i, y⟩ :=
  Iff.rfl

/-- Eventual fiber equality $V_1(i) = V_2(i)$ along $U$ implies equality of dependent Fubini sums
$\sum_{i \in U} V_1(i) = \sum_{i \in U} V_2(i)$. -/
lemma dfubiniSum_congr {Y : I → Type*} {U : Ultrafilter I} {V₁ V₂ : ∀ i, Ultrafilter (Y i)}
    (hV : ∀ᶠ i in (U : Filter I), V₁ i = V₂ i) :
    U.dfubiniSum V₁ = U.dfubiniSum V₂ := by
  ext S
  rw [mem_dfubiniSum_iff, mem_dfubiniSum_iff]
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · filter_upwards [h₁, hV] with i hi hVi using hVi ▸ hi
  · filter_upwards [h₂, hV] with i hi hVi using hVi.symm ▸ hi

/-- Projecting a dependent Fubini sum $\sum_{i \in U} V_i$ onto the base coordinate `Sigma.fst`
recovers $U$. -/
@[simp, grind =]
theorem map_fst_dfubiniSum {Y : I → Type*} (U : Ultrafilter I) (V : ∀ i, Ultrafilter (Y i)) :
    Ultrafilter.map Sigma.fst (U.dfubiniSum V) = U := by
  ext A
  rw [Ultrafilter.mem_map, mem_dfubiniSum_iff]
  have hEq : {i : I | {y : Y i | (⟨i, y⟩ : Σ i, Y i) ∈ Sigma.fst ⁻¹' A} ∈ V i} = A := by
    ext i
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    by_cases hi : i ∈ A
    · have hset : {y : Y i | i ∈ A} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hi
      rw [hset]
      exact ⟨fun _ ↦ hi, fun _ ↦ Filter.univ_mem⟩
    · have hset : {y : Y i | i ∈ A} = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hi
      rw [hset]
      exact ⟨fun hmem ↦ (Filter.empty_notMem (V i : Filter (Y i)) hmem).elim,
        fun h ↦ (hi h).elim⟩
  rw [hEq]

/-- The base ultrafilter $U$ is Rudin–Keisler reducible to the dependent Fubini sum
$\sum_{i \in U} V_i$. -/
theorem rudinKeislerLe_dfubiniSum {Y : I → Type*} (U : Ultrafilter I)
    (V : ∀ i, Ultrafilter (Y i)) :
    U.RudinKeislerLe (U.dfubiniSum V) :=
  rudinKeislerLe_iff.mpr ⟨Sigma.fst, map_fst_dfubiniSum U V⟩

/-- The dependent Fubini sum along a principal ultrafilter `pure i` pushes $V_i$ forward along
`Sigma.mk i`. -/
@[simp, grind =]
theorem pure_dfubiniSum {Y : I → Type*} (i : I) (V : ∀ i, Ultrafilter (Y i)) :
    (pure i : Ultrafilter I).dfubiniSum V = (V i).map (Sigma.mk i) := by
  ext S
  rw [mem_dfubiniSum_iff, Ultrafilter.mem_pure, Ultrafilter.mem_map]
  rfl

/-- The Cartesian Fubini sum $\sum_{i \in U}^{\times} V_i$ of an indexed family of ultrafilters
$V : I \to \mathrm{Ultrafilter}\;J$ along an ultrafilter $U$ on $I$, constructed via
`Ultrafilter.bind` as an ultrafilter on $I \times J$. -/
def fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) : Ultrafilter (I × J) :=
  U.bind fun i ↦ (V i).map (Prod.mk i)

/-- Definitional unfolding of `Ultrafilter.fubiniSum` via `Ultrafilter.bind`. -/
lemma fubiniSum_def (U : Ultrafilter I) (V : I → Ultrafilter J) :
    U.fubiniSum V = U.bind (fun i ↦ (V i).map (Prod.mk i)) :=
  rfl

/-- Membership characterization for the Cartesian Fubini sum `Ultrafilter.fubiniSum`. -/
@[simp, grind =]
lemma mem_fubiniSum_iff {U : Ultrafilter I} {V : I → Ultrafilter J} {S : Set (I × J)} :
    S ∈ U.fubiniSum V ↔ {i : I | {j : J | (i, j) ∈ S} ∈ V i} ∈ U :=
  Iff.rfl

/-- Coercing `U.fubiniSum V` to `Filter` equals the filter bind along `U` of the pushed-forward
fiber filters `(V i).map (Prod.mk i)`. -/
lemma coe_fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    ((U.fubiniSum V : Ultrafilter (I × J)) : Filter (I × J)) =
      Filter.bind (U : Filter I) (fun i ↦ Filter.map (Prod.mk i) (V i : Filter J)) :=
  rfl

/-- Eventuality characterization for the Cartesian Fubini sum `Ultrafilter.fubiniSum`. -/
@[simp, grind =]
lemma eventually_fubiniSum {U : Ultrafilter I} {V : I → Ultrafilter J} {p : I × J → Prop} :
    (∀ᶠ x in (U.fubiniSum V : Filter (I × J)), p x) ↔
      ∀ᶠ i in (U : Filter I), ∀ᶠ j in (V i : Filter J), p (i, j) :=
  Iff.rfl

/-- Eventual fiber equality $V_1 =_U V_2$ implies equality of Cartesian Fubini sums
$\sum_{i \in U}^{\times} V_1(i) = \sum_{i \in U}^{\times} V_2(i)$. -/
lemma fubiniSum_congr {U : Ultrafilter I} {V₁ V₂ : I → Ultrafilter J}
    (hV : V₁ =ᶠ[(U : Filter I)] V₂) :
    U.fubiniSum V₁ = U.fubiniSum V₂ := by
  ext S
  rw [mem_fubiniSum_iff, mem_fubiniSum_iff]
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · filter_upwards [h₁, hV] with i hi hVi using hVi ▸ hi
  · filter_upwards [h₂, hV] with i hi hVi using hVi.symm ▸ hi

/-- Pushing a constant-fiber dependent Fubini sum forward along `Equiv.sigmaEquivProd I J` yields
the Cartesian Fubini sum `Ultrafilter.fubiniSum`. -/
@[simp, grind =]
theorem map_sigmaEquivProd_dfubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    Ultrafilter.map (Equiv.sigmaEquivProd I J) (U.dfubiniSum V) = U.fubiniSum V := by
  ext S
  rw [Ultrafilter.mem_map, mem_dfubiniSum_iff, mem_fubiniSum_iff]
  rfl

/-- Pushing a Cartesian Fubini sum forward along `(Equiv.sigmaEquivProd I J).symm` recovers the
constant-fiber dependent Fubini sum `Ultrafilter.dfubiniSum`. -/
@[simp, grind =]
theorem map_sigmaEquivProd_symm_fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    Ultrafilter.map (Equiv.sigmaEquivProd I J).symm (U.fubiniSum V) = U.dfubiniSum V := by
  ext S
  rw [Ultrafilter.mem_map, mem_fubiniSum_iff, mem_dfubiniSum_iff]
  rfl

/-- For a constant-codomain family $V : I \to \mathrm{Ultrafilter}\;J$, the dependent Fubini sum
`U.dfubiniSum V` and the Cartesian Fubini sum `U.fubiniSum V` are Rudin–Keisler equivalent. -/
theorem rudinKeislerEquiv_dfubiniSum_fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    (U.dfubiniSum V).RudinKeislerEquiv (U.fubiniSum V) := by
  rw [← map_sigmaEquivProd_symm_fubiniSum]
  exact RudinKeislerEquiv.of_equiv (Equiv.sigmaEquivProd I J).symm (U.fubiniSum V)

/-- Projecting a Cartesian Fubini sum $\sum_{i \in U}^{\times} V_i$ onto the first coordinate
recovers $U$. -/
@[simp, grind =]
theorem map_fst_fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    Ultrafilter.map Prod.fst (U.fubiniSum V) = U := by
  rw [← map_sigmaEquivProd_dfubiniSum, (U.dfubiniSum V).map_map]
  exact map_fst_dfubiniSum U V

/-- The base ultrafilter $U$ is Rudin–Keisler reducible to the Cartesian Fubini sum
$\sum_{i \in U}^{\times} V_i$. -/
theorem rudinKeislerLe_fubiniSum (U : Ultrafilter I) (V : I → Ultrafilter J) :
    U.RudinKeislerLe (U.fubiniSum V) :=
  rudinKeislerLe_iff.mpr ⟨Prod.fst, map_fst_fubiniSum U V⟩

/-- The Cartesian Fubini sum along a principal ultrafilter `pure i` pushes $V_i$ forward along
`Prod.mk i`. -/
@[simp, grind =]
theorem pure_fubiniSum (i : I) (V : I → Ultrafilter J) :
    (pure i : Ultrafilter I).fubiniSum V = (V i).map (Prod.mk i) := by
  ext S
  rw [mem_fubiniSum_iff, Ultrafilter.mem_pure, Ultrafilter.mem_map]
  rfl

/-- The Fubini product $U \cdot W$ of two ultrafilters $U$ on $I$ and $W$ on $J$, defined as the
constant-fiber Cartesian Fubini sum $\sum_{i \in U}^{\times} W$ on $I \times J$. -/
def fubiniProd (U : Ultrafilter I) (W : Ultrafilter J) : Ultrafilter (I × J) :=
  U.fubiniSum fun _ ↦ W

/-- Definitional unfolding of `Ultrafilter.fubiniProd` as a constant-fiber `Ultrafilter.fubiniSum`.
-/
lemma fubiniProd_def (U : Ultrafilter I) (W : Ultrafilter J) :
    U.fubiniProd W = U.fubiniSum (fun _ ↦ W) :=
  rfl

/-- Membership characterization for the Fubini product `Ultrafilter.fubiniProd`. -/
@[simp, grind =]
lemma mem_fubiniProd_iff {U : Ultrafilter I} {W : Ultrafilter J} {S : Set (I × J)} :
    S ∈ U.fubiniProd W ↔ {i : I | {j : J | (i, j) ∈ S} ∈ W} ∈ U :=
  Iff.rfl

/-- Coercing `U.fubiniProd W` to `Filter` equals the filter bind along `U` of the pushed-forward
filters `W.map (Prod.mk i)`. -/
lemma coe_fubiniProd (U : Ultrafilter I) (W : Ultrafilter J) :
    ((U.fubiniProd W : Ultrafilter (I × J)) : Filter (I × J)) =
      Filter.bind (U : Filter I) (fun i ↦ Filter.map (Prod.mk i) (W : Filter J)) :=
  rfl

/-- Eventuality characterization for the Fubini product `Ultrafilter.fubiniProd`. -/
@[simp, grind =]
lemma eventually_fubiniProd {U : Ultrafilter I} {W : Ultrafilter J} {p : I × J → Prop} :
    (∀ᶠ x in (U.fubiniProd W : Filter (I × J)), p x) ↔
      ∀ᶠ i in (U : Filter I), ∀ᶠ j in (W : Filter J), p (i, j) :=
  Iff.rfl

/-- Left principal-factor formula for Fubini products: `pure i` times $W$ pushes $W$ forward along
`Prod.mk i`. -/
@[simp, grind =]
theorem pure_fubiniProd (i : I) (W : Ultrafilter J) :
    (pure i : Ultrafilter I).fubiniProd W = W.map (Prod.mk i) :=
  pure_fubiniSum i (fun _ ↦ W)

/-- Right principal-factor formula for Fubini products: $U$ times `pure j` pushes $U$ forward along
`fun i ↦ (i, j)`. -/
@[simp, grind =]
theorem fubiniProd_pure (U : Ultrafilter I) (j : J) :
    U.fubiniProd (pure j : Ultrafilter J) = U.map (fun i ↦ (i, j)) := by
  ext S
  rw [mem_fubiniProd_iff, Ultrafilter.mem_map]
  simp only [Ultrafilter.mem_pure]
  rfl

/-- Projecting a Fubini product $U \cdot W$ onto the first coordinate recovers $U$. -/
@[simp, grind =]
theorem map_fst_fubiniProd (U : Ultrafilter I) (W : Ultrafilter J) :
    Ultrafilter.map Prod.fst (U.fubiniProd W) = U :=
  map_fst_fubiniSum U (fun _ ↦ W)

/-- Projecting a Fubini product $U \cdot W$ onto the second coordinate recovers $W$. -/
@[simp, grind =]
theorem map_snd_fubiniProd (U : Ultrafilter I) (W : Ultrafilter J) :
    Ultrafilter.map Prod.snd (U.fubiniProd W) = W := by
  ext B
  rw [Ultrafilter.mem_map, mem_fubiniProd_iff]
  by_cases hB : B ∈ W
  · have hEq : {i : I | {j : J | (i, j) ∈ Prod.snd ⁻¹' B} ∈ W} = Set.univ := by
      ext i; simpa using hB
    simp only [hEq, hB, iff_true]
    exact Filter.univ_mem
  · have hEq : {i : I | {j : J | (i, j) ∈ Prod.snd ⁻¹' B} ∈ W} = ∅ := by
      ext i; simpa using hB
    simp only [hEq, hB, iff_false]
    exact Filter.empty_notMem (U : Filter I)

/-- Rectangle membership in a Fubini product: $A \times B \in U \cdot W$ holds if and only if
$A \in U$ and $B \in W$. -/
@[grind =]
theorem prod_mem_fubiniProd_iff {U : Ultrafilter I} {W : Ultrafilter J} {A : Set I} {B : Set J} :
    A ×ˢ B ∈ U.fubiniProd W ↔ A ∈ U ∧ B ∈ W := by
  have hprod : A ×ˢ B = Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B := rfl
  rw [hprod, ← Ultrafilter.mem_coe, Filter.inter_mem_iff, Ultrafilter.mem_coe, Ultrafilter.mem_coe,
    ← Ultrafilter.mem_map, ← Ultrafilter.mem_map, map_fst_fubiniProd, map_snd_fubiniProd]

/-- The left factor $U$ is Rudin–Keisler reducible to the Fubini product $U \cdot W$. -/
theorem rudinKeislerLe_fubiniProd_left (U : Ultrafilter I) (W : Ultrafilter J) :
    U.RudinKeislerLe (U.fubiniProd W) :=
  rudinKeislerLe_iff.mpr ⟨Prod.fst, map_fst_fubiniProd U W⟩

/-- The right factor $W$ is Rudin–Keisler reducible to the Fubini product $U \cdot W$. -/
theorem rudinKeislerLe_fubiniProd_right (U : Ultrafilter I) (W : Ultrafilter J) :
    W.RudinKeislerLe (U.fubiniProd W) :=
  rudinKeislerLe_iff.mpr ⟨Prod.snd, map_snd_fubiniProd U W⟩

/-- If $U$ refines `Filter.cofinite`, then the dependent Fubini sum $\sum_{i \in U} V_i$ refines
`Filter.cofinite`. -/
theorem dfubiniSum_le_cofinite_of_left {Y : I → Type*} {U : Ultrafilter I}
    {V : ∀ i, Ultrafilter (Y i)} (hU : (U : Filter I) ≤ Filter.cofinite) :
    (U.dfubiniSum V : Filter (Σ i, Y i)) ≤ Filter.cofinite :=
  (rudinKeislerLe_dfubiniSum U V).le_cofinite hU

/-- If $V_i$ refines `Filter.cofinite` eventually along $U$, then the dependent Fubini sum
$\sum_{i \in U} V_i$ refines `Filter.cofinite`. -/
theorem dfubiniSum_le_cofinite_of_eventually_right {Y : I → Type*} {U : Ultrafilter I}
    {V : ∀ i, Ultrafilter (Y i)}
    (hV : ∀ᶠ i in (U : Filter I), (V i : Filter (Y i)) ≤ Filter.cofinite) :
    (U.dfubiniSum V : Filter (Σ i, Y i)) ≤ Filter.cofinite := by
  intro S hS
  rw [Filter.mem_cofinite] at hS
  rw [Ultrafilter.mem_coe, mem_dfubiniSum_iff]
  filter_upwards [hV] with i hi
  exact hi (Filter.mem_cofinite.mpr (hS.preimage (sigma_mk_injective (i := i)).injOn))

/-- If $U$ refines `Filter.cofinite`, then the Cartesian Fubini sum
$\sum_{i \in U}^{\times} V_i$ refines `Filter.cofinite`. -/
theorem fubiniSum_le_cofinite_of_left {U : Ultrafilter I} {V : I → Ultrafilter J}
    (hU : (U : Filter I) ≤ Filter.cofinite) :
    (U.fubiniSum V : Filter (I × J)) ≤ Filter.cofinite :=
  (rudinKeislerLe_fubiniSum U V).le_cofinite hU

/-- If $V_i$ refines `Filter.cofinite` eventually along $U$, then the Cartesian Fubini sum
$\sum_{i \in U}^{\times} V_i$ refines `Filter.cofinite`. -/
theorem fubiniSum_le_cofinite_of_eventually_right {U : Ultrafilter I} {V : I → Ultrafilter J}
    (hV : ∀ᶠ i in (U : Filter I), (V i : Filter J) ≤ Filter.cofinite) :
    (U.fubiniSum V : Filter (I × J)) ≤ Filter.cofinite := by
  intro S hS
  rw [Filter.mem_cofinite] at hS
  rw [Ultrafilter.mem_coe, mem_fubiniSum_iff]
  filter_upwards [hV] with i hi
  exact hi (Filter.mem_cofinite.mpr (hS.preimage (Prod.mk_right_injective i).injOn))

/-- If the left factor $U$ refines `Filter.cofinite`, then the Fubini product $U \cdot W$ refines
`Filter.cofinite`. -/
theorem fubiniProd_le_cofinite_left {U : Ultrafilter I} {W : Ultrafilter J}
    (hU : (U : Filter I) ≤ Filter.cofinite) :
    (U.fubiniProd W : Filter (I × J)) ≤ Filter.cofinite :=
  fubiniSum_le_cofinite_of_left hU

/-- If the right factor $W$ refines `Filter.cofinite`, then the Fubini product $U \cdot W$ refines
`Filter.cofinite`. -/
theorem fubiniProd_le_cofinite_right {U : Ultrafilter I} {W : Ultrafilter J}
    (hW : (W : Filter J) ≤ Filter.cofinite) :
    (U.fubiniProd W : Filter (I × J)) ≤ Filter.cofinite :=
  (rudinKeislerLe_fubiniProd_right U W).le_cofinite hW

/-- The strict above-diagonal triangle $\{(m, n) \in \mathbb{N} \times \mathbb{N} \mid m < n\}$
belongs to $U \cdot W$ whenever $W$ refines `Filter.cofinite` on $\mathbb{N}$. -/
theorem lt_mem_fubiniProd_of_le_cofinite (U : Ultrafilter ℕ) {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    {p : ℕ × ℕ | p.1 < p.2} ∈ U.fubiniProd W := by
  rw [mem_fubiniProd_iff]
  refine Filter.Eventually.of_forall fun m ↦ ?_
  have hfin : {n : ℕ | ¬ m < n}.Finite :=
    (Set.finite_le_nat m).subset fun n hn ↦ Nat.le_of_not_lt hn
  exact hW (Filter.mem_cofinite.mpr hfin)

/-- The weak above-diagonal triangle $\{(m, n) \in \mathbb{N} \times \mathbb{N} \mid m \le n\}$
belongs to $U \cdot W$ whenever $W$ refines `Filter.cofinite` on $\mathbb{N}$. -/
theorem le_mem_fubiniProd_of_le_cofinite (U : Ultrafilter ℕ) {W : Ultrafilter ℕ}
    (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    {p : ℕ × ℕ | p.1 ≤ p.2} ∈ U.fubiniProd W :=
  Filter.mem_of_superset (lt_mem_fubiniProd_of_le_cofinite U hW) fun _ hp ↦ Nat.le_of_lt hp

/-- Whenever $U$ refines `Filter.cofinite` on $I$, the second coordinate projection
`Prod.snd : I × J → J` is not injective modulo $U \cdot W$. -/
theorem not_isInjMod_fubiniProd_snd {U : Ultrafilter I} (hU : (U : Filter I) ≤ Filter.cofinite)
    (W : Ultrafilter J) :
    ¬ (U.fubiniProd W : Filter (I × J)).IsInjMod Prod.snd := by
  rw [Filter.isInjMod_iff]
  rintro ⟨S, hS, hinj⟩
  rw [Ultrafilter.mem_coe, mem_fubiniProd_iff] at hS
  obtain ⟨i₁, hi₁⟩ := Filter.nonempty_of_mem hS
  have hcompl : ({i₁}ᶜ : Set I) ∈ U := hU (by simp)
  obtain ⟨i₂, hi₂S, hi₂ne⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS hcompl)
  obtain ⟨j, hj₁, hj₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hi₁ hi₂S)
  exact hi₂ne (congrArg Prod.fst (hinj hj₁ hj₂ rfl)).symm

/-- Whenever $U$ refines `Filter.cofinite` on $I$, the right factor $W$ is strictly Rudin–Keisler
below the Fubini product $U \cdot W$. -/
theorem rudinKeislerLt_fubiniProd_right {U : Ultrafilter I} (hU : (U : Filter I) ≤ Filter.cofinite)
    (W : Ultrafilter J) :
    W.RudinKeislerLt (U.fubiniProd W) := by
  have hlt : (Ultrafilter.map Prod.snd (U.fubiniProd W)).RudinKeislerLt (U.fubiniProd W) :=
    (rudinKeislerLt_map_iff_not_isInjMod Prod.snd (U.fubiniProd W)).mpr
      (not_isInjMod_fubiniProd_snd hU W)
  rwa [map_snd_fubiniProd] at hlt

/-- Non-vacuity witness: the Fubini product `(Filter.hyperfilter ℕ).fubiniProd (pure 0)` on
$\mathbb{N} \times \mathbb{N}$ refines `Filter.cofinite`. -/
theorem fubiniProd_hyperfilter_nat_le_cofinite :
    (((Filter.hyperfilter ℕ).fubiniProd (pure 0 : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ)) :
      Filter (ℕ × ℕ)) ≤ Filter.cofinite :=
  fubiniProd_le_cofinite_left Filter.hyperfilter_le_cofinite

/-- Positive non-vacuity witness for above-diagonal triangle membership: the strict above-diagonal
triangle belongs to `(pure 0).fubiniProd (Filter.hyperfilter ℕ)`. -/
theorem lt_mem_fubiniProd_hyperfilter_nat :
    {p : ℕ × ℕ | p.1 < p.2} ∈ (pure 0 : Ultrafilter ℕ).fubiniProd (Filter.hyperfilter ℕ) :=
  lt_mem_fubiniProd_of_le_cofinite (pure 0) Filter.hyperfilter_le_cofinite

/-- Negative non-tautology witness for above-diagonal triangle membership: the strict
above-diagonal triangle does not belong to `(Filter.hyperfilter ℕ).fubiniProd (pure 0)`. -/
theorem not_lt_mem_fubiniProd_pure_zero_nat :
    {p : ℕ × ℕ | p.1 < p.2} ∉ (Filter.hyperfilter ℕ).fubiniProd (pure 0 : Ultrafilter ℕ) := by
  rw [fubiniProd_pure, Ultrafilter.mem_map]
  have hEmpty : (fun i : ℕ ↦ (i, 0)) ⁻¹' {p : ℕ × ℕ | p.1 < p.2} = ∅ := by ext i; simp
  rw [hEmpty]
  exact Filter.empty_notMem (Filter.hyperfilter ℕ : Filter ℕ)

/-- Sharpness witness for `not_isInjMod_fubiniProd_snd`: when the left factor is principal
(`pure i`), `Prod.snd` is injective modulo `(pure i).fubiniProd W`. -/
theorem isInjMod_pure_fubiniProd_snd (i : I) (W : Ultrafilter J) :
    (((pure i : Ultrafilter I).fubiniProd W : Ultrafilter (I × J)) :
      Filter (I × J)).IsInjMod Prod.snd := by
  rw [Filter.isInjMod_iff]
  refine ⟨({i} : Set I) ×ˢ Set.univ, ?_, ?_⟩
  · rw [Ultrafilter.mem_coe, prod_mem_fubiniProd_iff]
    exact ⟨Ultrafilter.mem_pure.mpr rfl, Filter.univ_mem⟩
  · rintro ⟨i₁, j₁⟩ ⟨hi₁, -⟩ ⟨i₂, j₂⟩ ⟨hi₂, -⟩ hEq
    simp only [Set.mem_singleton_iff] at hi₁ hi₂
    subst hi₁ hi₂
    exact Prod.ext rfl hEq

/-- Active witness for `not_isInjMod_fubiniProd_snd`: `Prod.snd` is not injective modulo
`(Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)`. -/
theorem not_isInjMod_fubiniProd_hyperfilter_nat_snd :
    ¬ (((Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ) : Ultrafilter (ℕ × ℕ)) :
      Filter (ℕ × ℕ)).IsInjMod Prod.snd :=
  not_isInjMod_fubiniProd_snd Filter.hyperfilter_le_cofinite (Filter.hyperfilter ℕ)

/-- Active witness for `rudinKeislerLt_fubiniProd_right`: `Filter.hyperfilter ℕ` is strictly
Rudin–Keisler below `(Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)`. -/
theorem rudinKeislerLt_fubiniProd_hyperfilter_nat_right :
    (Filter.hyperfilter ℕ).RudinKeislerLt
      ((Filter.hyperfilter ℕ).fubiniProd (Filter.hyperfilter ℕ)) :=
  rudinKeislerLt_fubiniProd_right Filter.hyperfilter_le_cofinite (Filter.hyperfilter ℕ)

/-- Sharpness witness for `rudinKeislerLt_fubiniProd_right`: when the left factor is principal
(`pure i`), $W$ is Rudin–Keisler equivalent to `(pure i).fubiniProd W`, hence not strictly below
it. -/
theorem not_rudinKeislerLt_pure_fubiniProd_right (i : I) (W : Ultrafilter J) :
    ¬ W.RudinKeislerLt ((pure i : Ultrafilter I).fubiniProd W) := by
  intro hlt
  have hmap : Ultrafilter.map Prod.snd ((pure i : Ultrafilter I).fubiniProd W) = W :=
    map_snd_fubiniProd (pure i : Ultrafilter I) W
  exact ((rudinKeislerLt_map_iff_not_isInjMod Prod.snd ((pure i : Ultrafilter I).fubiniProd W)).mp
    (hmap.symm ▸ hlt)) (isInjMod_pure_fubiniProd_snd i W)

end FubiniSumAndProduct

end Ultrafilter
