module

public import PaperLib.GroupTheory.Sofic.Defs
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Perfect
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Topology.Algebra.Group.Perm

import PaperLib.Topology.Baire.Pettis
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Topology.Baire.Perfect

/-!
# Finitary Permutations, Automatic Continuity in Polish Symmetric Groups, and Metric Hamming Balls

This module develops the topological, descriptive, and metric-combinatorial theory of symmetric
groups `Equiv.Perm α`, building directly on `TauCeti.Algebra.GroupAction.FiniteSupportPerm`,
`TauCeti.Topology.Algebra.Group.Perm`, `PaperLib.Topology.Baire.Pettis`, and
`PaperLib.GroupTheory.Sofic.Defs`:

1. **Normality, properness, and topological density of finitary permutations**: normality of
   `Equiv.Perm.finitary α` in `Equiv.Perm α`, inclusion of transpositions `Equiv.swap`, explicit
   parity-swapping involution `Equiv.Perm.natParitySwap` witnessing `finitary ℕ < ⊤`, topological
   density `Dense (Equiv.Perm.finitary α : Set (Equiv.Perm α))` for arbitrary discrete spaces
   (without countability restrictions), perfection `PerfectSpace (Equiv.Perm α)` for infinite
   discrete spaces, and meagreness / Borel measurability of `finitary α` on countable infinite
   discrete carriers.
2. **Pettis's theorem and automatic continuity on Polish symmetric groups**: Borel specialization
   of Pettis's identity-neighborhood theorem (`MeasurableSet.inv_mul_self_mem_nhds_one`),
   clopenness of non-meagre or countable-index Borel subgroups of Polish symmetric groups, and
   automatic continuity of Baire-measurable and Borel-measurable group homomorphisms out of
   `Equiv.Perm α` for countable discrete `α` into any Lindelöf or second-countable topological
   group.
3. **Support-ball and Hamming-ball cardinality bounds**: finite `Finset` balls for moved-point
   support (`Equiv.Perm.supportBall`), unnormalized Hamming distance (`Equiv.Perm.hammingBall`),
   and strict normalized Hamming distance (`Equiv.Perm.openNormHammingBall`), together with exact
   degree-power upper bounds `≤ (Fintype.card α) ^ k`, strict inequalities `< (Fintype.card α) ^ k`
   for `2 ≤ Fintype.card α` and `1 ≤ k`, and the real-radius open normalized Hamming ball bound
   `≤ (Fintype.card α) ^ ⌊(Fintype.card α : ℝ) * ε⌋₊`.
4. **Centralizer and approximate centralizer of the standard cycle**: characterization of elements
   commuting with `finRotate n` as powers `(finRotate n) ^ (y 0 : ℕ)`, exact centralizer order
   `n` (`1 ≤ n`), and the `≤ n ^ (⌊(n : ℝ) * ε⌋₊ + 1)` cardinality bound on the `ε`-approximate
   centralizer `Equiv.Perm.approxCentralizerFinRotate`.

## Main declarations

- `Equiv.Perm.instNormalFinitary`, `Equiv.Perm.swap_mem_finitary`,
  `Equiv.Perm.finitary_eq_top_of_finite`, `Equiv.Perm.natParitySwap`,
  `Equiv.Perm.natParitySwap_notMem_finitary`, `Equiv.Perm.finitary_lt_top`,
  `Equiv.Perm.dense_finitary`, `Equiv.Perm.topologicalClosure_finitary`,
  `Equiv.Perm.instPerfectSpaceOfInfinite`, `Equiv.Perm.isMeagre_finitary`: normality, properness,
  topological density, perfection, and meagreness of the finitary symmetric subgroup.
- `MeasurableSet.inv_mul_self_mem_nhds_one`, `MeasurableSet.div_self_mem_nhds_one`,
  `Equiv.Perm.continuous_monoidHom_of_baireMeasurable_preimage`,
  `Equiv.Perm.continuous_monoidHom_of_measurable`,
  `Equiv.Perm.isClopen_subgroup_of_measurableSet_of_countable_quotient`: Borel Pettis theorem and
  automatic continuity on Polish symmetric groups.
- `Equiv.Perm.supportBall`, `Equiv.Perm.hammingBall`, `Equiv.Perm.openNormHammingBall`,
  `Equiv.Perm.card_supportBall_le_pow`, `Equiv.Perm.card_hammingBall_le_pow`,
  `Equiv.Perm.card_supportBall_lt_pow`, `Equiv.Perm.card_hammingBall_lt_pow`,
  `Equiv.Perm.card_openNormHammingBall_le_pow`: support and Hamming ball cardinality bounds.
- `Equiv.Perm.centralizerFinRotate`, `Equiv.Perm.approxCentralizerFinRotate`,
  `Equiv.Perm.commute_finRotate_iff`, `Equiv.Perm.centralizerFinRotateEquivFin`,
  `Equiv.Perm.card_centralizerFinRotate`, `Equiv.Perm.card_approxCentralizerFinRotate_le_pow`:
  exact and approximate centralizers of `finRotate n`.

## References

* S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse, *A note on intrinsic topologies of
  groups*, arXiv:2506.11500 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped Pointwise


section BorelPettis

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Pettis's theorem for Borel sets (left-inverse product form)**: in a Baire topological group
equipped with its Borel $\sigma$-algebra, for every non-meagre Borel-measurable subset
$A \subseteq G$, the product $A^{-1} * A$ is a neighborhood of $1 \in G$. -/
@[to_additive /-- **Pettis's theorem for Borel sets (negation-sum form)**: in a Baire additive
topological group equipped with its Borel $\sigma$-algebra, for every non-meagre Borel-measurable
subset $A \subseteq G$, $-A + A$ is a neighborhood of $0 \in G$. -/]
theorem MeasurableSet.inv_mul_self_mem_nhds_one {A : Set G}
    (hA : MeasurableSet A) (hAm : ¬ IsMeagre A) :
    A⁻¹ * A ∈ 𝓝 (1 : G) :=
  hA.baireMeasurableSet.inv_mul_self_mem_nhds_one hAm

/-- **Pettis's theorem for Borel sets (right-quotient form)**: in a Baire topological group
equipped with its Borel $\sigma$-algebra, for every non-meagre Borel-measurable subset
$A \subseteq G$, the quotient $A / A$ is a neighborhood of $1 \in G$. -/
@[to_additive /-- **Pettis's theorem for Borel sets (difference form)**: in a Baire additive
topological group equipped with its Borel $\sigma$-algebra, for every non-meagre Borel-measurable
subset $A \subseteq G$, $A - A$ is a neighborhood of $0 \in G$. -/]
theorem MeasurableSet.div_self_mem_nhds_one {A : Set G}
    (hA : MeasurableSet A) (hAm : ¬ IsMeagre A) :
    A / A ∈ 𝓝 (1 : G) :=
  hA.baireMeasurableSet.div_self_mem_nhds_one hAm

end BorelPettis

namespace Equiv.Perm


section FinitaryAlgebra

variable {α : Type*}

/-- Pointwise moved-point characterization of `Equiv.Perm.finitary`: a permutation belongs to
`finitary α` if and only if `{x : α | σ x ≠ x}` is finite. -/
theorem mem_finitary_iff_finite_setOf_ne {σ : Perm α} :
    σ ∈ finitary α ↔ {x : α | σ x ≠ x}.Finite := by
  rw [mem_finitary]
  rfl

/-- On a finite decidable type, every permutation belongs to `Equiv.Perm.finitary` (its moved-point
set is `σ.support`). -/
theorem mem_finitary_finset_iff [Fintype α] [DecidableEq α] (σ : Perm α) :
    σ ∈ finitary α ↔ (σ.supportFinset : _root_.Set α).Finite := by
  rw [mem_finitary_iff_finite_setOf_ne]
  have heq : {x : α | σ x ≠ x} = (σ.supportFinset : _root_.Set α) := by
    ext x
    simp [mem_supportFinset_iff]
  rw [heq]

/-- The finitary symmetric subgroup `Equiv.Perm.finitary α` is a normal subgroup of
`Equiv.Perm α`. -/
instance instNormalFinitary (α : Type*) : (finitary α).Normal where
  conj_mem σ hσ g := by
    rw [mem_finitary] at hσ ⊢
    have hconj : g * σ * g⁻¹ = (g⁻¹)⁻¹ * σ * g⁻¹ := by simp
    rw [hconj, TauCeti.finite_compl_fixedBy_conj]
    exact hσ

/-- Every transposition `Equiv.swap x y` moves at most two points and hence belongs to
`Equiv.Perm.finitary α`. -/
theorem swap_mem_finitary [DecidableEq α] (x y : α) :
    Equiv.swap x y ∈ finitary α := by
  rw [mem_finitary_iff_finite_setOf_ne]
  refine (({x, y} : _root_.Set α).toFinite).subset fun z hz ↦ ?_
  by_contra hnot
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
  exact hz (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

/-- On any finite type `α`, `Equiv.Perm.finitary α` is the whole symmetric group `⊤`. -/
@[simp, grind =]
theorem finitary_eq_top_of_finite [Finite α] :
    finitary α = ⊤ := by
  ext σ
  simp [Set.toFinite]

/-- The parity-swapping involution $\pi : \mathbb{N} \simeq \mathbb{N}$ defined by
$\pi(2k) = 2k + 1$ and $\pi(2k + 1) = 2k$. -/
def natParitySwap : Perm ℕ where
  toFun n := if n % 2 = 0 then n + 1 else n - 1
  invFun n := if n % 2 = 0 then n + 1 else n - 1
  left_inv n := by
    dsimp only
    split_ifs <;> omega
  right_inv n := by
    dsimp only
    split_ifs <;> omega

/-- Definitional evaluation formula for `Equiv.Perm.natParitySwap`. -/
theorem natParitySwap_def (n : ℕ) :
    natParitySwap n = if n % 2 = 0 then n + 1 else n - 1 := rfl

/-- `Equiv.Perm.natParitySwap` maps `2 * k` to `2 * k + 1`. -/
@[simp, grind =]
theorem natParitySwap_two_mul (k : ℕ) :
    natParitySwap (2 * k) = 2 * k + 1 := by
  rw [natParitySwap_def]
  split_ifs with h
  · rfl
  · omega

/-- `Equiv.Perm.natParitySwap` maps `2 * k + 1` to `2 * k`. -/
@[simp, grind =]
theorem natParitySwap_two_mul_add_one (k : ℕ) :
    natParitySwap (2 * k + 1) = 2 * k := by
  rw [natParitySwap_def]
  split_ifs with h <;> omega

/-- Applying `Equiv.Perm.natParitySwap` twice returns `n`. -/
@[simp, grind =]
theorem natParitySwap_apply_apply (n : ℕ) :
    natParitySwap (natParitySwap n) = n := by
  rw [natParitySwap_def (natParitySwap n), natParitySwap_def n]
  split_ifs <;> omega

/-- `Equiv.Perm.natParitySwap` is an involution (`natParitySwap * natParitySwap = 1`). -/
@[simp, grind =]
theorem natParitySwap_mul_self :
    natParitySwap * natParitySwap = 1 := by
  ext n
  exact natParitySwap_apply_apply n

/-- `Equiv.Perm.natParitySwap` has no fixed points on `ℕ`. -/
theorem natParitySwap_apply_ne (n : ℕ) :
    natParitySwap n ≠ n := by
  rw [natParitySwap_def]
  split_ifs <;> omega

/-- Every natural number is moved by `Equiv.Perm.natParitySwap`: its moved-point set is
`_root_.Set.univ`. -/
@[simp, grind =]
theorem support_natParitySwap_eq_univ :
    {n : ℕ | natParitySwap n ≠ n} = _root_.Set.univ :=
  _root_.Set.eq_univ_of_forall natParitySwap_apply_ne

/-- `Equiv.Perm.natParitySwap` does not belong to `Equiv.Perm.finitary ℕ`. -/
theorem natParitySwap_notMem_finitary :
    natParitySwap ∉ finitary ℕ := by
  rw [mem_finitary_iff_finite_setOf_ne, support_natParitySwap_eq_univ]
  exact _root_.Set.infinite_univ

/-- On `ℕ`, `Equiv.Perm.finitary ℕ` is a strictly proper subgroup of `Equiv.Perm ℕ`. -/
theorem finitary_nat_lt_top :
    finitary ℕ < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦
    natParitySwap_notMem_finitary (h ▸ Subgroup.mem_top natParitySwap)

/-- On any infinite type `α`, `Equiv.Perm.finitary α` is a strictly proper subgroup of
`Equiv.Perm α`. -/
theorem finitary_lt_top [Infinite α] :
    finitary α < ⊤ := by
  classical
  let e : ℕ ↪ α := Infinite.natEmbedding α
  let π : Perm α := Equiv.Perm.viaEmbedding natParitySwap e
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hπ : π ∈ finitary α := htop ▸ Subgroup.mem_top π
  rw [mem_finitary_iff_finite_setOf_ne] at hπ
  have hrange : (_root_.Set.range e).Finite := by
    refine hπ.subset ?_
    rintro _ ⟨n, rfl⟩
    change Equiv.Perm.viaEmbedding natParitySwap e (e n) ≠ e n
    rw [Equiv.Perm.viaEmbedding_apply]
    exact fun heq ↦ natParitySwap_apply_ne n (e.injective heq)
  exact _root_.Set.infinite_range_of_injective e.injective hrange

/-- Factorization into a pointwise stabilizer element and a finitary permutation: for every
permutation `σ : Perm α` and every finite subset `F : Finset α`, there exist
`h ∈ fixingSubgroup (Perm α) (F : Set α)` and `f ∈ finitary α` such that `σ⁻¹ = h * f`. -/
theorem exists_fixingSubgroup_mul_finitary (σ : Perm α) (F : Finset α) :
    ∃ h ∈ fixingSubgroup (Perm α) (F : _root_.Set α), ∃ f ∈ finitary α, σ⁻¹ = h * f := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨σ⁻¹, by simp, 1, Subgroup.one_mem _, (mul_one σ⁻¹).symm⟩
  | @insert a F₀ ha ih =>
    rcases ih with ⟨h₀, hh₀, f₀, hf₀, hfac⟩
    let t : Perm α := Equiv.swap a (h₀⁻¹ a)
    have ht_fin : t ∈ finitary α := swap_mem_finitary a (h₀⁻¹ a)
    refine ⟨h₀ * t, ?_, t * f₀, Subgroup.mul_mem _ ht_fin hf₀, ?_⟩
    · rw [mem_fixingSubgroup_iff] at hh₀ ⊢
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb₀
      · change (h₀ * t) b = b
        simp [t, mul_apply]
      · have hba : b ≠ a := fun h ↦ ha (h ▸ hb₀)
        have hfix₀ : h₀ b = b := hh₀ b hb₀
        have hbinv : b ≠ h₀⁻¹ a := by
          intro hEq
          have : h₀ b = a := by simp [hEq]
          exact hba (hfix₀.symm.trans this)
        change h₀ (t b) = b
        rw [Equiv.swap_apply_of_ne_of_ne hba hbinv]
        exact hfix₀
    · calc
        σ⁻¹ = h₀ * f₀ := hfac
        _ = h₀ * (t * t) * f₀ := by simp [t]
        _ = (h₀ * t) * (t * f₀) := by group

end FinitaryAlgebra

section FinitaryTopology

variable {α : Type*} [TopologicalSpace α] [DiscreteTopology α]

/-- **Topological density of finitary permutations**: for any discrete topological space `α`
(without countability restrictions), `Equiv.Perm.finitary α` is dense in `Equiv.Perm α` with
respect to the pointwise convergence topology. -/
theorem dense_finitary :
    Dense (finitary α : _root_.Set (Perm α)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨σ, hσU⟩
  have hcont : Continuous (fun τ : Perm α ↦ σ * τ) := continuous_const.mul continuous_id
  have hnhds : (σ * ·) ⁻¹' U ∈ 𝓝 (1 : Perm α) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hσU)
  rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hnhds with ⟨s, hs_fin, hsU⟩
  rcases exists_fixingSubgroup_mul_finitary σ hs_fin.toFinset with ⟨h, hh, f, hf, hfac⟩
  have hh_s : h ∈ fixingSubgroup (Perm α) s := by
    rw [mem_fixingSubgroup_iff] at hh ⊢
    intro x hx
    exact hh x (hs_fin.mem_toFinset.mpr hx)
  have hf_inv_eq : σ * h = f⁻¹ := by
    calc
      σ * h = (h⁻¹ * σ⁻¹)⁻¹ := by group
      _ = (h⁻¹ * (h * f))⁻¹ := by rw [hfac]
      _ = f⁻¹ := by group
  refine ⟨f⁻¹, ⟨?_, Subgroup.inv_mem _ hf⟩⟩
  rw [← hf_inv_eq]
  exact hsU hh_s

/-- The topological closure of `Equiv.Perm.finitary α` in `Equiv.Perm α` is `⊤`. -/
@[simp, grind =]
theorem topologicalClosure_finitary :
    (finitary α).topologicalClosure = ⊤ := by
  ext σ
  simp only [Subgroup.mem_top, iff_true]
  change σ ∈ closure (finitary α : _root_.Set (Perm α))
  exact dense_finitary σ

/-- For any infinite discrete space `α`, `Equiv.Perm α` has no isolated points (`PerfectSpace`). -/
instance instPerfectSpaceOfInfinite [Infinite α] : PerfectSpace (Perm α) := by
  classical
  refine ⟨preperfect_iff_nhds.mpr fun σ _ U hU ↦ ?_⟩
  have hcont : Continuous (fun τ : Perm α ↦ σ * τ) := continuous_const.mul continuous_id
  have hnhds : (σ * ·) ⁻¹' U ∈ 𝓝 (1 : Perm α) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  rcases hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hnhds with ⟨s, hs_fin, hsU⟩
  obtain ⟨a, -, ha⟩ := _root_.Set.infinite_univ.exists_notMem_finite hs_fin
  obtain ⟨b, -, hb⟩ := _root_.Set.infinite_univ.exists_notMem_finite (hs_fin.insert a)
  have hab : a ≠ b := fun h ↦ hb (h ▸ _root_.Set.mem_insert a s)
  have hbs : b ∉ s := fun h ↦ hb (_root_.Set.mem_insert_of_mem a h)
  let t : Perm α := Equiv.swap a b
  have ht_fix : t ∈ fixingSubgroup (Perm α) s := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    have hxb : x ≠ b := fun h ↦ hbs (h ▸ hx)
    exact Equiv.swap_apply_of_ne_of_ne hxa hxb
  refine ⟨σ * t, ⟨hsU ht_fix, trivial⟩, fun heq ↦ ?_⟩
  have ht1 : t = 1 := mul_left_cancel (heq.trans (mul_one σ).symm)
  have : t a = a := by rw [ht1, one_apply]
  exact hab (by simpa [t] using this.symm)

/-- On a countably infinite discrete space `α`, `Equiv.Perm.finitary α` is a countable meagre
subset of the Polish group `Equiv.Perm α`. -/
theorem isMeagre_finitary [Countable α] [Infinite α] :
    IsMeagre (finitary α : _root_.Set (Perm α)) :=
  (_root_.Set.countable_coe_iff.mp (inferInstance : Countable ↥(finitary α))).isMeagre

/-- On a countable discrete space `α`, `Equiv.Perm.finitary α` is a Borel-measurable subset of
`Equiv.Perm α`. -/
theorem measurableSet_finitary [Countable α]
    [MeasurableSpace (Perm α)] [BorelSpace (Perm α)] :
    MeasurableSet (finitary α : _root_.Set (Perm α)) :=
  (_root_.Set.countable_coe_iff.mp (inferInstance : Countable ↥(finitary α))).measurableSet

end FinitaryTopology


section AutomaticContinuity

variable {α H : Type*} [TopologicalSpace α] [DiscreteTopology α] [Countable α]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- **Automatic continuity of Baire-measurable homomorphisms on Polish symmetric groups**: for any
countable discrete space `α` and any Lindelöf (in particular, second-countable) topological group
`H`, every group homomorphism `Φ : Equiv.Perm α →* H` whose open preimages have the property of
Baire is continuous. -/
theorem continuous_monoidHom_of_baireMeasurable_preimage [LindelofSpace H]
    (Φ : Perm α →* H) (hΦ : ∀ U : _root_.Set H, IsOpen U → BaireMeasurableSet (Φ ⁻¹' U)) :
    Continuous Φ :=
  Φ.continuous_of_baireMeasurable_preimage hΦ

/-- **Automatic continuity of Borel-measurable homomorphisms on Polish symmetric groups**: for any
countable discrete space `α` and any Lindelöf (in particular, second-countable) topological group
`H` with Borel-measurable opens, every Borel-measurable group homomorphism
`Φ : Equiv.Perm α →* H` is continuous. -/
theorem continuous_monoidHom_of_measurable [LindelofSpace H]
    [MeasurableSpace (Perm α)] [BorelSpace (Perm α)]
    [MeasurableSpace H] [OpensMeasurableSpace H]
    (Φ : Perm α →* H) (hΦ : Measurable Φ) :
    Continuous Φ :=
  Φ.continuous_of_measurable hΦ

/-- Every Borel-measurable subgroup of countable index in `Equiv.Perm α` (`α` countable discrete)
is clopen. -/
theorem isClopen_subgroup_of_measurableSet_of_countable_quotient
    [MeasurableSpace (Perm α)] [BorelSpace (Perm α)]
    (G : Subgroup (Perm α)) [Countable (Perm α ⧸ G)]
    (hG : MeasurableSet (G : _root_.Set (Perm α))) :
    IsClopen (G : _root_.Set (Perm α)) :=
  G.isClopen_of_baireMeasurableSet_of_countable_quotient hG.baireMeasurableSet

end AutomaticContinuity


section HammingBalls

/-- The closed moved-point support ball
$\{\sigma \in \mathrm{Perm}(\alpha) \mid |\mathrm{supp}(\sigma)| \le k\}$ of radius
$k \in \mathbb{N}$ on a finite decidable type $\alpha$. -/
def supportBall (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun σ : Perm α ↦ σ.supportFinset.card ≤ k

/-- Definitional unfolding of `Equiv.Perm.supportBall`. -/
theorem supportBall_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    supportBall α k = Finset.univ.filter (fun σ : Perm α ↦ σ.supportFinset.card ≤ k) := rfl

/-- Membership characterization for `Equiv.Perm.supportBall`. -/
@[simp, grind =]
theorem mem_supportBall {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {σ : Perm α} :
    σ ∈ supportBall α k ↔ σ.supportFinset.card ≤ k := by simp [supportBall]

/-- The closed unnormalized Hamming ball
$\{\tau \in \mathrm{Perm}(\alpha) \mid d_H(\sigma_0, \tau) \le k\}$ around $\sigma_0$. -/
def hammingBall {α : Type*} [Fintype α] [DecidableEq α] (σ₀ : Perm α) (k : ℕ) : Finset (Perm α) :=
  Finset.univ.filter fun τ : Perm α ↦ hammingDist ⇑σ₀ ⇑τ ≤ k

/-- Definitional unfolding of `Equiv.Perm.hammingBall`. -/
theorem hammingBall_def {α : Type*} [Fintype α] [DecidableEq α] (σ₀ : Perm α) (k : ℕ) :
    hammingBall σ₀ k = Finset.univ.filter (fun τ : Perm α ↦ hammingDist ⇑σ₀ ⇑τ ≤ k) := rfl

/-- Membership characterization for `Equiv.Perm.hammingBall`. -/
@[simp, grind =]
theorem mem_hammingBall {α : Type*} [Fintype α] [DecidableEq α] {σ₀ τ : Perm α} {k : ℕ} :
    τ ∈ hammingBall σ₀ k ↔ hammingDist ⇑σ₀ ⇑τ ≤ k := by simp [hammingBall]

/-- Unnormalized Hamming distance between permutations equals the moved-point support cardinality
of `σ₀⁻¹ * τ`. -/
theorem hammingDist_eq_card_support_inv_mul {α : Type*} [Fintype α] [DecidableEq α]
    (σ₀ τ : Perm α) :
    hammingDist ⇑σ₀ ⇑τ = (σ₀⁻¹ * τ).supportFinset.card := by
  exact_mod_cast (hammingDist_eq_movedNorm σ₀ τ).trans (movedNorm_apply (σ₀⁻¹ * τ))

/-- Left translation `σ ↦ σ₀ * σ` maps `supportBall α k` bijectively onto `hammingBall σ₀ k`. -/
theorem card_hammingBall_eq_card_supportBall {α : Type*} [Fintype α] [DecidableEq α]
    (σ₀ : Perm α) (k : ℕ) :
    (hammingBall σ₀ k).card = (supportBall α k).card := by
  refine Finset.card_bij (fun τ _ ↦ σ₀⁻¹ * τ)
    (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun σ hσ ↦ ⟨σ₀ * σ, ?_, by simp⟩)
  · rw [mem_hammingBall, hammingDist_eq_card_support_inv_mul] at hτ
    exact mem_supportBall.mpr hτ
  · rw [mem_hammingBall, hammingDist_eq_card_support_inv_mul, inv_mul_cancel_left]
    exact mem_supportBall.mp hσ

/-- At radius `0`, `supportBall α 0` is the singleton `{1}`. -/
@[simp, grind =]
theorem supportBall_zero (α : Type*) [Fintype α] [DecidableEq α] :
    supportBall α 0 = {1} := by
  ext σ
  simp [mem_supportBall]

/-- On any finite type, `supportBall α 1` is also `{1}` because no permutation moves
exactly one point. -/
theorem supportBall_one (α : Type*) [Fintype α] [DecidableEq α] :
    supportBall α 1 = {1} := by
  ext σ
  simp only [mem_supportBall, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hne
  have htwo : 2 ≤ σ.supportFinset.card := one_lt_card_supportFinset_of_ne_one hne
  omega

/-- If `k < n`, encoding each `σ ∈ supportBall (Fin n) k` along a `k`-element superset
`S σ ⊇ σ.support` injects `{σ // σ ∈ supportBall (Fin n) k}` into injective tuples
`Fin k → Fin n`. -/
private theorem exists_injective_supportBall_encoding {n k : ℕ} (hkn : k < n) :
    ∃ enc : {σ // σ ∈ supportBall (Fin n) k} → (Fin k → Fin n),
      Function.Injective enc ∧ ∀ x, Function.Injective (enc x) := by
  have hexists_sup : ∀ σ ∈ supportBall (Fin n) k,
      ∃ S : Finset (Fin n), σ.supportFinset ⊆ S ∧ S.card = k := by
    intro σ hσ
    exact Finset.exists_superset_card_eq (mem_supportBall.mp hσ) (by simp [hkn.le])
  choose S hS_sub hS_card using hexists_sup
  refine ⟨fun x i ↦ x.val ((S x.val x.property).orderEmbOfFin (hS_card x.val x.property) i), ?_, ?_⟩
  · rintro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
    apply Subtype.ext
    have himg : ∀ (σ : Perm (Fin n)) (hσ : σ ∈ supportBall (Fin n) k),
        Finset.univ.image (fun i : Fin k ↦ σ ((S σ hσ).orderEmbOfFin (hS_card σ hσ) i)) =
          S σ hσ := by
      intro σ hσ
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        set a := (S σ hσ).orderEmbOfFin (hS_card σ hσ) i
        have haS : a ∈ S σ hσ := (S σ hσ).orderEmbOfFin_mem (hS_card σ hσ) i
        by_cases ha_supp : a ∈ σ.supportFinset
        · have hσa_ne : σ (σ a) ≠ σ a := fun h ↦ (mem_supportFinset_iff.mp ha_supp) (σ.injective h)
          exact hS_sub σ hσ (mem_supportFinset_iff.mpr hσa_ne)
        · have hfix : σ a = a := notMem_supportFinset_iff.mp ha_supp
          simpa [hfix] using haS
      · intro hyS
        have hyinvS : σ⁻¹ y ∈ S σ hσ := by
          by_cases hysupp : σ⁻¹ y ∈ σ.supportFinset
          · exact hS_sub σ hσ hysupp
          · have hfix_inv : σ (σ⁻¹ y) = σ⁻¹ y := notMem_supportFinset_iff.mp hysupp
            have hfix : σ⁻¹ y = y := by simpa using hfix_inv.symm
            simpa [hfix] using hyS
        have hyrange : σ⁻¹ y ∈ _root_.Set.range ((S σ hσ).orderEmbOfFin (hS_card σ hσ)) := by
          rw [Finset.range_orderEmbOfFin]
          exact hyinvS
        rcases hyrange with ⟨i, hi⟩
        exact ⟨i, by simp [hi]⟩
    have hS_eq : S σ₁ hσ₁ = S σ₂ hσ₂ := by
      rw [← himg σ₁ hσ₁, ← himg σ₂ hσ₂]
      exact congrArg (Finset.univ.image ·) heq
    have hemb_eq : ∀ i : Fin k,
        (S σ₁ hσ₁).orderEmbOfFin (hS_card σ₁ hσ₁) i =
          (S σ₂ hσ₂).orderEmbOfFin (hS_card σ₂ hσ₂) i := by
      intro i
      have hsub : ∀ (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k),
          A = B → A.orderEmbOfFin hA i = B.orderEmbOfFin hB i := by
        rintro A _ hA hB rfl
        rfl
      exact hsub _ _ _ _ hS_eq
    ext x
    by_cases hx : x ∈ S σ₁ hσ₁
    · have hx1 : x ∈ _root_.Set.range ((S σ₁ hσ₁).orderEmbOfFin (hS_card σ₁ hσ₁)) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hx1 with ⟨i, hi⟩
      have hval : σ₁ ((S σ₁ hσ₁).orderEmbOfFin (hS_card σ₁ hσ₁) i) =
          σ₂ ((S σ₂ hσ₂).orderEmbOfFin (hS_card σ₂ hσ₂) i) := congrFun heq i
      have harg : x = (S σ₁ hσ₁).orderEmbOfFin (hS_card σ₁ hσ₁) i := hi.symm
      have hEqPerm : σ₁ x = σ₂ x := by
        rw [harg, hval, ← hemb_eq i]
      exact congrArg Fin.val hEqPerm
    · have hx1 : σ₁ x = x := notMem_supportFinset_iff.mp fun h ↦ hx (hS_sub σ₁ hσ₁ h)
      have hx2 : σ₂ x = x := notMem_supportFinset_iff.mp fun h ↦ hx (hS_eq ▸ hS_sub σ₂ hσ₂ h)
      rw [hx1, hx2]
  · intro x i₁ i₂ h
    exact ((S x.val x.property).orderEmbOfFin (hS_card x.val x.property)).injective
        (x.val.injective h)

/-- Auxiliary support-ball bound on `Fin n`: for `k = 0 ∨ 1 ≤ n`,
`#(supportBall (Fin n) k) ≤ n ^ k`, and strictly `< n ^ k` whenever `2 ≤ n` and `1 ≤ k`. -/
private theorem card_supportBall_fin_le_and_lt {n k : ℕ} :
    ((k = 0 ∨ 1 ≤ n) → (supportBall (Fin n) k).card ≤ n ^ k) ∧
      (2 ≤ n → 1 ≤ k → (supportBall (Fin n) k).card < n ^ k) := by
  constructor
  · intro hkn
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hn1 : 1 ≤ n := hkn.resolve_left hk0
    by_cases hkn_ge : n ≤ k
    · let z0 : Fin n := ⟨0, hn1⟩
      let enc : Perm (Fin n) → (Fin k → Fin n) := fun σ i ↦
        if hi : (i : ℕ) < n then σ ⟨i, hi⟩ else z0
      have henc : Function.Injective enc := by
        intro σ₁ σ₂ h
        apply Equiv.ext
        intro x
        have hx : (x : ℕ) < k := lt_of_lt_of_le x.isLt hkn_ge
        have heval := congrFun h ⟨x.val, hx⟩
        simpa [enc, x.isLt] using heval
      calc
        (supportBall (Fin n) k).card ≤ Fintype.card (Perm (Fin n)) := Finset.card_le_univ _
        _ ≤ Fintype.card (Fin k → Fin n) := Fintype.card_le_of_injective enc henc
        _ = n ^ k := by simp
    · push Not at hkn_ge
      rcases exists_injective_supportBall_encoding hkn_ge with ⟨enc, henc, -⟩
      have hcard := Fintype.card_le_of_injective enc henc
      rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  · intro hn2 hk1
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · rw [supportBall_one]
      simp only [Finset.card_singleton, pow_one]
      omega
    have hk2 : 2 ≤ k := by omega
    by_cases hkn_ge : n ≤ k
    · let z0 : Fin n := ⟨0, by omega⟩
      let z1 : Fin n := ⟨1, hn2⟩
      let enc : Perm (Fin n) → (Fin k → Fin n) := fun σ i ↦
        if hi : (i : ℕ) < n then σ ⟨i, hi⟩ else z0
      have henc : Function.Injective enc := by
        intro σ₁ σ₂ h
        apply Equiv.ext
        intro x
        have hx : (x : ℕ) < k := lt_of_lt_of_le x.isLt hkn_ge
        have heval := congrFun h ⟨x.val, hx⟩
        simpa [enc, x.isLt] using heval
      have hnot_surj : ¬ Function.Surjective enc := by
        rintro hsurj
        rcases hsurj (fun _ ↦ z0) with ⟨σ, hσ⟩
        have h0n : (0 : ℕ) < n := by omega
        have h1n : (1 : ℕ) < n := hn2
        have h0 : enc σ ⟨0, by omega⟩ = z0 := congrFun hσ ⟨0, by omega⟩
        have h1 : enc σ ⟨1, by omega⟩ = z0 := congrFun hσ ⟨1, by omega⟩
        have h0' : σ z0 = z0 := by simpa [enc, z0, h0n] using h0
        have h1' : σ z1 = z0 := by simpa [enc, z1, h1n] using h1
        have heq01 : (0 : ℕ) = 1 := congrArg Fin.val (σ.injective (h0'.trans h1'.symm))
        omega
      have hlt_univ : Fintype.card (Perm (Fin n)) < Fintype.card (Fin k → Fin n) :=
        Fintype.card_lt_of_injective_not_surjective enc henc hnot_surj
      calc
        (supportBall (Fin n) k).card ≤ Fintype.card (Perm (Fin n)) := Finset.card_le_univ _
        _ < Fintype.card (Fin k → Fin n) := hlt_univ
        _ = n ^ k := by simp
    · push Not at hkn_ge
      rcases exists_injective_supportBall_encoding hkn_ge with ⟨enc, henc, henc_coord⟩
      have hnot_surj : ¬ Function.Surjective enc := by
        rintro hsurj
        let z0 : Fin n := ⟨0, by omega⟩
        rcases hsurj (fun _ ↦ z0) with ⟨x, heq⟩
        have h01 : enc x ⟨0, by omega⟩ = enc x ⟨1, hk2⟩ := by rw [heq]
        have hi01 : (0 : ℕ) = 1 := congrArg Fin.val (henc_coord x h01)
        omega
      have hlt := Fintype.card_lt_of_injective_not_surjective enc henc hnot_surj
      rwa [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hlt

/-- Transporting `supportBall` along a bijection `e : α ≃ β` preserves cardinality. -/
theorem card_supportBall_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (k : ℕ) :
    (supportBall α k).card = (supportBall β k).card := by
  refine Finset.card_bij (fun σ _ ↦ e.permCongr σ)
    (fun σ hσ ↦ ?_)
    (fun _ _ _ _ h ↦ e.permCongr.injective h)
    (fun τ hτ ↦ ⟨e.permCongr.symm τ, ?_, e.permCongr.apply_symm_apply τ⟩)
  · rw [mem_supportBall] at hσ ⊢
    rwa [card_support_permCongr e σ]
  · rw [mem_supportBall] at hτ ⊢
    have hsymm : e.permCongr.symm τ = e.symm.permCongr τ := rfl
    rw [hsymm, card_support_permCongr e.symm τ]
    exact hτ

/-- **Support-ball cardinality bound**: for any finite decidable type `α` and `k : ℕ` with
`k = 0` or `1 ≤ Fintype.card α`, `#(supportBall α k) ≤ (Fintype.card α) ^ k`. -/
theorem card_supportBall_le_pow {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : k = 0 ∨ 1 ≤ Fintype.card α) :
    (supportBall α k).card ≤ (Fintype.card α) ^ k := by
  rw [card_supportBall_congr (Fintype.equivFin α) k]
  exact card_supportBall_fin_le_and_lt.1 hk

/-- **Support-ball cardinality bound on nonempty finite types**: for `[Nonempty α]` and every
`k : ℕ`, `#(supportBall α k) ≤ (Fintype.card α) ^ k`. -/
theorem card_supportBall_le_pow_of_nonempty {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (k : ℕ) :
    (supportBall α k).card ≤ (Fintype.card α) ^ k :=
  card_supportBall_le_pow (Or.inr Fintype.card_pos)

/-- **Unnormalized Hamming-ball cardinality bound**: for any finite decidable type `α`,
`σ₀ : Perm α`, and `k : ℕ` with `k = 0` or `1 ≤ Fintype.card α`,
`#(hammingBall σ₀ k) ≤ (Fintype.card α) ^ k`. -/
theorem card_hammingBall_le_pow {α : Type*} [Fintype α] [DecidableEq α] (σ₀ : Perm α) {k : ℕ}
    (hk : k = 0 ∨ 1 ≤ Fintype.card α) :
    (hammingBall σ₀ k).card ≤ (Fintype.card α) ^ k := by
  rw [card_hammingBall_eq_card_supportBall]
  exact card_supportBall_le_pow hk

/-- **Strict support-ball cardinality bound**: when `2 ≤ Fintype.card α` (`[Nontrivial α]`) and
`1 ≤ k`, `#(supportBall α k) < (Fintype.card α) ^ k`. -/
theorem card_supportBall_lt_pow {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    {k : ℕ} (hk : 1 ≤ k) :
    (supportBall α k).card < (Fintype.card α) ^ k := by
  rw [card_supportBall_congr (Fintype.equivFin α) k]
  exact card_supportBall_fin_le_and_lt.2 Fintype.one_lt_card hk

/-- **Strict Hamming-ball cardinality bound**: when `2 ≤ Fintype.card α` (`[Nontrivial α]`) and
`1 ≤ k`, `#(hammingBall σ₀ k) < (Fintype.card α) ^ k`. -/
theorem card_hammingBall_lt_pow {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (σ₀ : Perm α) {k : ℕ} (hk : 1 ≤ k) :
    (hammingBall σ₀ k).card < (Fintype.card α) ^ k := by
  rw [card_hammingBall_eq_card_supportBall]
  exact card_supportBall_lt_pow hk

/-- The open normalized Hamming ball
$\{\tau \in \mathrm{Perm}(\alpha) \mid \bar{d}_H(\sigma_0, \tau) < \varepsilon\}$ around
$\sigma_0$. -/
noncomputable def openNormHammingBall {α : Type*} [Fintype α] (σ₀ : Perm α) (ε : ℝ) :
    Finset (Perm α) := by
  classical exact Finset.univ.filter fun τ : Perm α ↦ σ₀.normHammingDist τ < ε

/-- Definitional unfolding of `Equiv.Perm.openNormHammingBall`. -/
theorem openNormHammingBall_def {α : Type*} [Fintype α] (σ₀ : Perm α) (ε : ℝ) :
    openNormHammingBall σ₀ ε =
      by classical exact Finset.univ.filter (fun τ : Perm α ↦ σ₀.normHammingDist τ < ε) := rfl

/-- Membership characterization for `Equiv.Perm.openNormHammingBall`. -/
@[simp, grind =]
theorem mem_openNormHammingBall {α : Type*} [Fintype α] {σ₀ τ : Perm α} {ε : ℝ} :
    τ ∈ openNormHammingBall σ₀ ε ↔ σ₀.normHammingDist τ < ε := by
  classical simp [openNormHammingBall_def]

/-- Left-translation invariance of the cardinality of `Equiv.Perm.openNormHammingBall`. -/
theorem card_openNormHammingBall_eq_one {α : Type*} [Fintype α] (σ₀ : Perm α) (ε : ℝ) :
    (openNormHammingBall σ₀ ε).card = (openNormHammingBall (1 : Perm α) ε).card := by
  refine Finset.card_bij (fun τ _ ↦ σ₀⁻¹ * τ)
    (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun σ hσ ↦ ⟨σ₀ * σ, ?_, by simp⟩)
  · rw [mem_openNormHammingBall] at hτ ⊢
    have heq : (1 : Perm α).normHammingDist (σ₀⁻¹ * τ) = σ₀.normHammingDist τ := by
      rw [← normHammingDist_mul_left σ₀, mul_one, mul_inv_cancel_left]
    rwa [heq]
  · rw [mem_openNormHammingBall] at hσ ⊢
    have heq : σ₀.normHammingDist (σ₀ * σ) = (1 : Perm α).normHammingDist σ := by
      simpa using normHammingDist_mul_left σ₀ 1 σ
    rwa [heq]

/-- For `ε ≤ 0`, the open normalized Hamming ball around `σ₀` is empty. -/
theorem openNormHammingBall_eq_empty_of_nonpos {α : Type*} [Fintype α] (σ₀ : Perm α)
    {ε : ℝ} (hε : ε ≤ 0) :
    openNormHammingBall σ₀ ε = ∅ := by
  ext τ
  simp only [mem_openNormHammingBall, Finset.notMem_empty, iff_false, not_lt]
  exact hε.trans (normHammingDist_nonneg σ₀ τ)

/-- **Open normalized Hamming-ball cardinality bound**: on any nonempty finite type `α` and for
every `ε ≥ 0`, `#(openNormHammingBall σ₀ ε) ≤ (Fintype.card α) ^ ⌊(Fintype.card α : ℝ) * ε⌋₊`. -/
theorem card_openNormHammingBall_le_pow {α : Type*} [Fintype α] [Nonempty α]
    (σ₀ : Perm α) {ε : ℝ} (hε : 0 ≤ ε) :
    (openNormHammingBall σ₀ ε).card ≤
      (Fintype.card α) ^ ⌊(Fintype.card α : ℝ) * ε⌋₊ := by
  classical
  have hnonneg : 0 ≤ (Fintype.card α : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have hsub : openNormHammingBall σ₀ ε ⊆ hammingBall σ₀ ⌊(Fintype.card α : ℝ) * ε⌋₊ := by
    intro τ hτ
    rw [mem_openNormHammingBall, normHammingDist_eq_hammingDist_div] at hτ
    rw [mem_hammingBall]
    have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hlt_mul : (hammingDist ⇑σ₀ ⇑τ : ℝ) < (Fintype.card α : ℝ) * ε := by
      have hdiv := (div_lt_iff₀ hcard_pos).mp hτ
      linarith
    exact not_lt.mp fun hgt ↦ hlt_mul.not_ge ((Nat.floor_lt hnonneg).mp hgt).le
  exact (Finset.card_le_card hsub).trans
    (card_hammingBall_le_pow σ₀ (Or.inr Fintype.card_pos))

end HammingBalls


section CycleApproxCentralizer

/-- The finset of permutations in `Perm (Fin n)` commuting with `finRotate n`. -/
def centralizerFinRotate (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun y : Perm (Fin n) ↦ finRotate n * y = y * finRotate n

/-- Definitional unfolding of `Equiv.Perm.centralizerFinRotate`. -/
theorem centralizerFinRotate_def (n : ℕ) :
    centralizerFinRotate n =
      Finset.univ.filter (fun y : Perm (Fin n) ↦ finRotate n * y = y * finRotate n) := rfl

/-- Membership characterization for `Equiv.Perm.centralizerFinRotate`. -/
@[simp, grind =]
theorem mem_centralizerFinRotate {n : ℕ} {y : Perm (Fin n)} :
    y ∈ centralizerFinRotate n ↔ finRotate n * y = y * finRotate n := by simp [centralizerFinRotate]

/-- **Centralizer characterization of the standard cycle**: for `1 ≤ n` (`[NeZero n]`), a
permutation `y : Perm (Fin n)` commutes with `finRotate n` if and only if
`y = (finRotate n) ^ (y 0).val`. -/
theorem commute_finRotate_iff {n : ℕ} [NeZero n] {y : Perm (Fin n)} :
    finRotate n * y = y * finRotate n ↔ y = (finRotate n) ^ (y 0).val := by
  constructor
  · intro hcomm
    have hpow : ∀ r : ℕ, ((finRotate n) ^ r) (y 0) = y (((finRotate n) ^ r) 0) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        calc
          ((finRotate n) ^ (r + 1)) (y 0)
            = finRotate n (((finRotate n) ^ r) (y 0)) := by rw [pow_succ', mul_apply]
          _ = (finRotate n * y) (((finRotate n) ^ r) 0) := by rw [ih, mul_apply]
          _ = y (finRotate n (((finRotate n) ^ r) 0)) := by rw [hcomm, mul_apply]
          _ = y (((finRotate n) ^ (r + 1)) 0) := by rw [pow_succ', mul_apply]
    apply Equiv.ext
    intro x
    calc
      y x = y (((finRotate n) ^ x.val) 0) := by
            congr 1; exact (Fin.ext (by simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt x.isLt])).symm
      _ = ((finRotate n) ^ x.val) (y 0) := (hpow x.val).symm
      _ = ((finRotate n) ^ (y 0).val) x :=
            Fin.ext (by rw [Fin.coe_finRotate_pow, Fin.coe_finRotate_pow, add_comm])
  · intro hy
    set m : ℕ := (y 0).val
    have hy' : y = (finRotate n) ^ m := hy
    rw [hy', ← pow_succ', ← pow_succ]

/-- Explicit bijection `{y // y ∈ centralizerFinRotate n} ≃ Fin n` (`[NeZero n]`) sending `y` to
`y 0` and `k : Fin n` to `(finRotate n) ^ k.val`. -/
def centralizerFinRotateEquivFin (n : ℕ) [NeZero n] :
    {y : Perm (Fin n) // y ∈ centralizerFinRotate n} ≃ Fin n where
  toFun y := y.val 0
  invFun k := ⟨(finRotate n) ^ k.val,
    mem_centralizerFinRotate.mpr (by rw [← pow_succ', ← pow_succ])⟩
  left_inv y := Subtype.ext (commute_finRotate_iff.mp (mem_centralizerFinRotate.mp y.property)).symm
  right_inv k := Fin.ext (by simp [Fin.coe_finRotate_pow, Nat.mod_eq_of_lt k.isLt])

/-- Forward evaluation of `Equiv.Perm.centralizerFinRotateEquivFin`. -/
@[simp, grind =]
theorem centralizerFinRotateEquivFin_apply {n : ℕ} [NeZero n]
    (y : {y : Perm (Fin n) // y ∈ centralizerFinRotate n}) :
    centralizerFinRotateEquivFin n y = y.val 0 := rfl

/-- Inverse evaluation of `Equiv.Perm.centralizerFinRotateEquivFin`. -/
@[simp, grind =]
theorem centralizerFinRotateEquivFin_symm_apply {n : ℕ} [NeZero n] (k : Fin n) :
    ((centralizerFinRotateEquivFin n).symm k : Perm (Fin n)) = (finRotate n) ^ k.val := rfl

/-- **Exact centralizer cardinality of `finRotate n`**: for `1 ≤ n`, exactly `n` permutations in
`Perm (Fin n)` commute with `finRotate n`. -/
theorem card_centralizerFinRotate {n : ℕ} (hn : 1 ≤ n) :
    (centralizerFinRotate n).card = n := by
  have : NeZero n := ⟨by omega⟩
  have hcard := Fintype.card_congr (centralizerFinRotateEquivFin n)
  rwa [Fintype.card_coe, Fintype.card_fin] at hcard

/-- The `ε`-approximate centralizer
$\{y \in \mathrm{Perm}(\mathrm{Fin}\,n) \mid \bar{d}_H(\gamma_n y, y \gamma_n) < \varepsilon\}$
of the standard cycle `finRotate n`. -/
noncomputable def approxCentralizerFinRotate (n : ℕ) (ε : ℝ) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun y : Perm (Fin n) ↦
    (finRotate n * y).normHammingDist (y * finRotate n) < ε

/-- Definitional unfolding of `Equiv.Perm.approxCentralizerFinRotate`. -/
theorem approxCentralizerFinRotate_def (n : ℕ) (ε : ℝ) :
    approxCentralizerFinRotate n ε = by
      classical
      exact Finset.univ.filter (fun y : Perm (Fin n) ↦
        (finRotate n * y).normHammingDist (y * finRotate n) < ε) := rfl

/-- Membership characterization for `Equiv.Perm.approxCentralizerFinRotate`. -/
@[simp, grind =]
theorem mem_approxCentralizerFinRotate {n : ℕ} {ε : ℝ} {y : Perm (Fin n)} :
    y ∈ approxCentralizerFinRotate n ε ↔
      (finRotate n * y).normHammingDist (y * finRotate n) < ε := by
  classical simp [approxCentralizerFinRotate_def]

/-- **Approximate centralizer cardinality bound for the standard cycle**: for every `n ≥ 1` and
`ε ≥ 0`, `#(approxCentralizerFinRotate n ε) ≤ n ^ (⌊(n : ℝ) * ε⌋₊ + 1)`. -/
theorem card_approxCentralizerFinRotate_le_pow {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (approxCentralizerFinRotate n ε).card ≤ n ^ (⌊(n : ℝ) * ε⌋₊ + 1) := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let γ : Perm (Fin n) := finRotate n
  have hnorm_comm : ∀ y : Perm (Fin n),
      (γ * y).normHammingDist (y * γ) =
        (1 : Perm (Fin n)).normHammingDist (y⁻¹ * γ⁻¹ * y * γ) := by
    intro y
    have hmul : (γ * y)⁻¹ * (y * γ) = y⁻¹ * γ⁻¹ * y * γ := by group
    rw [← normHammingDist_mul_left (γ * y)⁻¹, inv_mul_cancel, hmul]
  let enc : {y // y ∈ approxCentralizerFinRotate n ε} →
      Fin n × {z // z ∈ openNormHammingBall (1 : Perm (Fin n)) ε} := fun y ↦
    ⟨y.val 0, ⟨y.val⁻¹ * γ⁻¹ * y.val * γ, by
      rw [mem_openNormHammingBall, ← hnorm_comm]
      exact mem_approxCentralizerFinRotate.mp y.property⟩⟩
  have henc_inj : Function.Injective enc := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    apply Subtype.ext
    have h0 : y₁ 0 = y₂ 0 := congrArg Prod.fst heq
    have hz : y₁⁻¹ * γ⁻¹ * y₁ * γ = y₂⁻¹ * γ⁻¹ * y₂ * γ :=
      congrArg Subtype.val (congrArg Prod.snd heq)
    have hconj : y₁⁻¹ * γ⁻¹ * y₁ = y₂⁻¹ * γ⁻¹ * y₂ := mul_right_cancel hz
    let w : Perm (Fin n) := y₁ * y₂⁻¹
    have hw_fix : w (y₂ 0) = y₂ 0 := by
      simp [w, mul_apply, h0]
    have hw_comm_inv : (y₁ * y₂⁻¹) * γ⁻¹ = γ⁻¹ * (y₁ * y₂⁻¹) := by
      calc
        (y₁ * y₂⁻¹) * γ⁻¹ = y₁ * (y₂⁻¹ * γ⁻¹ * y₂) * y₂⁻¹ := by group
        _ = y₁ * (y₁⁻¹ * γ⁻¹ * y₁) * y₂⁻¹ := by rw [← hconj]
        _ = γ⁻¹ * (y₁ * y₂⁻¹) := by group
    have hw_comm : γ * w = w * γ := by
      change γ * (y₁ * y₂⁻¹) = (y₁ * y₂⁻¹) * γ
      calc
        γ * (y₁ * y₂⁻¹) = γ * ((y₁ * y₂⁻¹) * γ⁻¹) * γ := by group
        _ = γ * (γ⁻¹ * (y₁ * y₂⁻¹)) * γ := by rw [hw_comm_inv]
        _ = (y₁ * y₂⁻¹) * γ := by group
    have hw_eq_pow : w = γ ^ (w 0).val := commute_finRotate_iff.mp hw_comm
    have hw0 : w 0 = 0 := by
      have heval : w (y₂ 0) = y₂ 0 + w 0 :=
        (congrArg (fun f : Perm (Fin n) ↦ f (y₂ 0)) hw_eq_pow).trans
          (Fin.ext (by rw [Fin.coe_finRotate_pow, Fin.val_add]))
      exact add_left_cancel (by rw [add_zero, ← heval, hw_fix])
    have hw1 : w = 1 := by
      rw [hw_eq_pow, hw0, Fin.val_zero, pow_zero]
    exact mul_inv_eq_one.mp hw1
  have hle_prod : (approxCentralizerFinRotate n ε).card ≤
      n * (openNormHammingBall (1 : Perm (Fin n)) ε).card := by
    have hcard := Fintype.card_le_of_injective enc henc_inj
    rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have hball : (openNormHammingBall (1 : Perm (Fin n)) ε).card ≤ n ^ ⌊(n : ℝ) * ε⌋₊ := by
    simpa [Fintype.card_fin] using card_openNormHammingBall_le_pow (1 : Perm (Fin n)) hε
  calc
    (approxCentralizerFinRotate n ε).card
      ≤ n * (openNormHammingBall (1 : Perm (Fin n)) ε).card := hle_prod
    _ ≤ n * n ^ ⌊(n : ℝ) * ε⌋₊ := Nat.mul_le_mul_left n hball
    _ = n ^ (⌊(n : ℝ) * ε⌋₊ + 1) := by rw [pow_succ']

end CycleApproxCentralizer


section Witnesses

/-- Positive finitary witness on `ℕ`: the transposition `Equiv.swap 0 1` belongs to
`Equiv.Perm.finitary ℕ` and is nontrivial. -/
theorem exists_ne_one_mem_finitary_nat :
    ∃ σ : Perm ℕ, σ ≠ 1 ∧ σ ∈ finitary ℕ :=
  ⟨Equiv.swap 0 1, fun h ↦ by
    have : Equiv.swap (0 : ℕ) 1 0 = 0 := by rw [h, one_apply]
    norm_num at this, swap_mem_finitary 0 1⟩

/-- Negative finitary witness on `ℕ`: `Equiv.Perm.natParitySwap` does not belong to
`Equiv.Perm.finitary ℕ`. -/
theorem exists_notMem_finitary_nat :
    ∃ σ : Perm ℕ, σ ∉ finitary ℕ :=
  ⟨natParitySwap, natParitySwap_notMem_finitary⟩

/-- Exact support-ball witness on `Perm (Fin 3)` (`[Nontrivial (Fin 3)]`): `supportBall (Fin 3) 2`
has `4` elements (`1` plus the `3` transpositions), strictly below `3 ^ 2 = 9`. -/
theorem card_supportBall_fin_three_two :
    (supportBall (Fin 3) 2).card = 4 := by decide

/-- Non-membership witness for `supportBall (Fin 3) 2`: `finRotate 3` moves all `3` points and
lies outside `supportBall (Fin 3) 2`. -/
theorem finRotate_three_notMem_supportBall_two :
    finRotate 3 ∉ supportBall (Fin 3) 2 := by decide

/-- Positive centralizer witness on `Perm (Fin 4)`: `(finRotate 4) ^ 2` commutes with `finRotate 4`
and is non-identity. -/
theorem finRotate_four_sq_mem_centralizer :
    (finRotate 4) ^ 2 ∈ centralizerFinRotate 4 ∧ (finRotate 4) ^ 2 ≠ 1 := by decide

/-- Negative centralizer witness on `Perm (Fin 4)`: `Equiv.swap 0 1` does not commute with
`finRotate 4`. -/
theorem swap_zero_one_notMem_centralizerFinRotate_four :
    Equiv.swap (0 : Fin 4) 1 ∉ centralizerFinRotate 4 := by decide

end Witnesses

end Equiv.Perm
