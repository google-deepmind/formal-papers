module

public import PaperLib.GroupTheory.Finite.PiNilpotent
public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian

import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Atoms.Finite
import TauCeti.GroupTheory.Index.Basic

/-!
# Prime Partitions, $\pi$-Sylowizers, Complete Hall $\sigma$-Sets, and $c$-Permutability

Structural infrastructure for prime-partition ($\sigma$-) methods and Gaschütz $\pi$-sylowizers:

1. **Prime partitions, $\sigma(G)$, and $\pi$-numbers**: `Group.IsPrimePartition`, active indices
   `Group.sigmaIndices σ G`, `Group.sigmaSet σ G = σ '' Group.sigmaIndices σ G`, and positive
   $\pi$-numbers `Nat.IsPiNumber π n` with Hall cardinality and index bridges.
2. **Gaschütz $\pi$-sylowizers** (`Subgroup.IsPiSylowizer`): subgroups $S \le G$ maximal with
   respect to containing $R$ as a Hall $\pi$-subgroup, `isHallPiSubgroup_subgroupOf_iff_finite`,
   `MulEquiv` invariance, and finite-group existence `Subgroup.exists_isPiSylowizer_ge`.
3. **Complete Hall $\sigma$-sets, $\sigma$-full groups, and Sylow type**:
   `Subgroup.IsCompleteHallSigmaSet`, quotient and normal-subgroup reductions, `Group.IsSigmaFull`,
   `Group.IsSigmaFullOfSylowType`, subgroup/quotient/homomorphic-image closure, and
   `Group.IsSolvable.isSigmaFullOfSylowType`.
4. **Permutability, $c$-permutability, $\sigma$-permutability, and finite-group helpers**:
   join/meet cardinality on `Subgroup.ArePermutable`, `Subgroup.AreCPermutable`,
   `Subgroup.IsSigmaPermutable`, `Subgroup.mul_eq_univ_of_coprime_index`, maximal subgroups of prime
   index in finite nilpotent groups (`Group.IsNilpotent.normal_and_prime_index_of_isCoatom`,
   `Group.IsNilpotent.exists_isCoatom_index_eq`), and Frattini restriction to Hall subgroups of
   finite nilpotent groups (`Group.IsNilpotent.subgroupOf_frattini_le_frattini`).
5. **Domain-authentic `[Nontrivial]` separation witnesses**: `Group.evenOddPrimePartition`,
   $\sigma$-fullness of Sylow type, sylowizers, and `AreCPermutable` vs. `¬ ArePermutable` on
   $\mathrm{Sym}(3)$, and failure of `Group.IsSigmaFull` on $A_5$ for
   `Group.threeFivePrimePartition`.

## Main declarations

- `Group.IsPrimePartition`, `Group.sigmaIndices`, `Group.sigmaSet`,
  `Group.IsPrimePartition.finite_sigmaIndices`, `Group.IsPrimePartition.finite_sigmaSet`,
  `Nat.IsPiNumber`, `Group.isPiGroup_iff_isPiNumber_card`,
  `Subgroup.IsHallPiSubgroup.isPiNumber_card`, `Subgroup.IsHallPiSubgroup.isPiNumber_compl_index`.
- `Subgroup.IsPiSylowizer`, `Subgroup.isHallPiSubgroup_subgroupOf_iff_finite`,
  `Subgroup.exists_isPiSylowizer_ge`, `Subgroup.exists_isPiSylowizer`.
- `Subgroup.IsHallPiSubgroup.map_of_surjective`, `Subgroup.IsHallPiSubgroup.subgroupOf_inf_normal`,
  `Subgroup.IsCompleteHallSigmaSet`, `Subgroup.IsCompleteHallSigmaSet.map_quotient`,
  `Subgroup.IsCompleteHallSigmaSet.inf_normal`, `Group.IsSigmaFull`,
  `Group.isSigmaFull_iff_forall_exists`, `Group.IsSigmaFullOfSylowType`,
  `Group.IsSigmaFullOfSylowType.isSigmaFull`, `Group.IsSigmaFullOfSylowType.subgroup`,
  `Group.IsSigmaFullOfSylowType.of_surjective`, `Group.IsSigmaFullOfSylowType.quotient`,
  `MulEquiv.isSigmaFullOfSylowType_congr`, `Group.IsSolvable.isSigmaFullOfSylowType`.
- `Subgroup.ArePermutable.sup_card_mul_inf_card`, `Subgroup.AreCPermutable`,
  `Subgroup.IsSigmaPermutable`, `Subgroup.mul_eq_univ_of_coprime_index`,
  `Group.IsNilpotent.normal_and_prime_index_of_isCoatom`,
  `Group.IsNilpotent.exists_isCoatom_index_eq`,
  `Group.IsNilpotent.subgroupOf_frattini_le_frattini`.
- `Group.evenOddPrimePartition`, `Group.isPrimePartition_evenOddPrimePartition`,
  `Group.isSigmaFullOfSylowType_evenOdd_perm_fin_three`,
  `Subgroup.isPiSylowizer_alternatingGroup_and_swap_perm_fin_three`,
  `Subgroup.areCPermutable_and_not_arePermutable_perm_fin_three`,
  `Group.threeFivePrimePartition`, `Group.not_isSigmaFull_threeFive_alternatingGroup_fin_five`.

## References

* Zhenya Liu, Wenbin Guo, *The permutability of $\sigma_i$-sylowizers of some
  $\sigma_i$-subgroups in finite groups*, arXiv:2301.02337 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Pointwise IsMulCommutative

/-! ### 1. Prime partitions, $\sigma(G)$, and $\pi$-numbers -/

namespace Group

section PrimePartitions

variable {ι : Type*}

/-- A family $\sigma : \iota \to \mathrm{Set}\;\mathbb{N}$ is a *prime partition* if every element
of every $\sigma(i)$ is prime, every prime lies in some $\sigma(i)$, and distinct parts are
disjoint. -/
def IsPrimePartition (σ : ι → Set ℕ) : Prop :=
  (∀ i p, p ∈ σ i → p.Prime) ∧ (∀ p : ℕ, p.Prime → ∃ i : ι, p ∈ σ i) ∧
    Pairwise fun i j ↦ Disjoint (σ i) (σ j)

theorem isPrimePartition_def (σ : ι → Set ℕ) :
    IsPrimePartition σ = ((∀ i p, p ∈ σ i → p.Prime) ∧
      (∀ p : ℕ, p.Prime → ∃ i : ι, p ∈ σ i) ∧ Pairwise fun i j ↦ Disjoint (σ i) (σ j)) := by rfl

@[simp, grind =]
theorem isPrimePartition_iff {σ : ι → Set ℕ} :
    IsPrimePartition σ ↔ (∀ i p, p ∈ σ i → p.Prime) ∧
      (∀ p : ℕ, p.Prime → ∃ i : ι, p ∈ σ i) ∧ Pairwise fun i j ↦ Disjoint (σ i) (σ j) := Iff.rfl

/-- Every element of a part $\sigma(i)$ of a prime partition is prime. -/
theorem IsPrimePartition.prime_of_mem {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {i : ι} {p : ℕ}
    (hp : p ∈ σ i) : p.Prime := hσ.1 i p hp

/-- Every prime belongs to at least one part $\sigma(i)$ of a prime partition. -/
theorem IsPrimePartition.exists_mem {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {p : ℕ}
    (hp : p.Prime) : ∃ i : ι, p ∈ σ i := hσ.2.1 p hp

/-- Distinct indices of a prime partition give disjoint prime sets. -/
theorem IsPrimePartition.disjoint {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {i j : ι}
    (hij : i ≠ j) : Disjoint (σ i) (σ j) := hσ.2.2 hij

/-- If an element belongs to both $\sigma(i)$ and $\sigma(j)$ in a prime partition, then $i = j$. -/
theorem IsPrimePartition.eq_of_mem {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {i j : ι} {p : ℕ}
    (hi : p ∈ σ i) (hj : p ∈ σ j) : i = j := by
  by_contra hij; exact Set.disjoint_left.mp (hσ.disjoint hij) hi hj

/-- Every prime belongs to a unique part $\sigma(i)$ of a prime partition. -/
theorem IsPrimePartition.existsUnique_mem {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {p : ℕ}
    (hp : p.Prime) : ∃! i : ι, p ∈ σ i :=
  let ⟨i, hi⟩ := hσ.exists_mem hp; ⟨i, hi, fun _ hj ↦ hσ.eq_of_mem hj hi⟩

/-- In a prime partition, distinct indices satisfy $\sigma(j) \subseteq (\sigma(i))^c$. -/
theorem IsPrimePartition.subset_compl_of_ne {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) {i j : ι}
    (hij : i ≠ j) : σ j ⊆ (σ i)ᶜ := Disjoint.subset_compl_left (hσ.disjoint hij)

end PrimePartitions

/-- Active indices $i \in \iota$ for which $\sigma(i)$ contains a prime divisor of `Nat.card α`. -/
def sigmaIndices {ι : Type*} (σ : ι → Set ℕ) (α : Type*) : Set ι :=
  {i : ι | ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card α ∧ p ∈ σ i}

theorem sigmaIndices_def {ι : Type*} (σ : ι → Set ℕ) (α : Type*) :
    sigmaIndices σ α = {i : ι | ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card α ∧ p ∈ σ i} := by rfl

/-- The active partition parts $\sigma(\alpha) = \sigma '' \mathrm{sigmaIndices}\;\sigma\;\alpha$.
-/
def sigmaSet {ι : Type*} (σ : ι → Set ℕ) (α : Type*) : Set (Set ℕ) :=
  σ '' sigmaIndices σ α

theorem sigmaSet_def {ι : Type*} (σ : ι → Set ℕ) (α : Type*) :
    sigmaSet σ α = σ '' sigmaIndices σ α := by rfl

section SigmaIndices

@[simp, grind =]
theorem mem_sigmaIndices_iff {ι : Type*} {α : Type*} {σ : ι → Set ℕ} {i : ι} :
    i ∈ sigmaIndices σ α ↔ ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card α ∧ p ∈ σ i := Iff.rfl

@[simp, grind =]
theorem mem_sigmaSet_iff {ι : Type*} {α : Type*} {σ : ι → Set ℕ} {π : Set ℕ} :
    π ∈ sigmaSet σ α ↔ ∃ i ∈ sigmaIndices σ α, σ i = π := Iff.rfl

variable {ι : Type*} {G : Type*} [Group G]

/-- Subgroup monotonicity: `sigmaIndices σ K ⊆ sigmaIndices σ G` for every subgroup $K \le G$. -/
theorem sigmaIndices_subgroup_subset (σ : ι → Set ℕ) (K : Subgroup G) :
    sigmaIndices σ K ⊆ sigmaIndices σ G :=
  fun _ ⟨p, hp, hdvd, hpσ⟩ ↦ ⟨p, hp, hdvd.trans K.card_subgroup_dvd_card, hpσ⟩

/-- Subgroup monotonicity for `sigmaSet`. -/
theorem sigmaSet_subgroup_subset (σ : ι → Set ℕ) (K : Subgroup G) :
    sigmaSet σ K ⊆ sigmaSet σ G := Set.image_mono (sigmaIndices_subgroup_subset σ K)

/-- Quotient monotonicity: `sigmaIndices σ (G ⧸ N) ⊆ sigmaIndices σ G` for any $N \le G$. -/
theorem sigmaIndices_quotient_subset (σ : ι → Set ℕ) (N : Subgroup G) :
    sigmaIndices σ (G ⧸ N) ⊆ sigmaIndices σ G :=
  fun _ ⟨p, hp, hdvd, hpσ⟩ ↦ ⟨p, hp, hdvd.trans (N.index_eq_card ▸ N.index_dvd_card), hpσ⟩

/-- Quotient monotonicity for `sigmaSet`. -/
theorem sigmaSet_quotient_subset (σ : ι → Set ℕ) (N : Subgroup G) :
    sigmaSet σ (G ⧸ N) ⊆ sigmaSet σ G := Set.image_mono (sigmaIndices_quotient_subset σ N)

/-- For a finite group $G$ and a prime partition $\sigma$, `sigmaIndices σ G` is finite. -/
theorem IsPrimePartition.finite_sigmaIndices [Finite G] {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) : (sigmaIndices σ G).Finite := by
  have hcard : Nat.card G ≠ 0 := Nat.card_pos.ne'
  let f : sigmaIndices σ G → (Nat.card G).primeFactors := fun ⟨_, hi⟩ ↦
    ⟨Classical.choose hi, Nat.mem_primeFactors.mpr
      ⟨(Classical.choose_spec hi).1, (Classical.choose_spec hi).2.1, hcard⟩⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective f fun ⟨_, hi⟩ ⟨_, hj⟩ hij ↦ Subtype.ext ?_)
  have hp_eq : Classical.choose hi = Classical.choose hj := congrArg Subtype.val hij
  exact hσ.eq_of_mem (hp_eq ▸ (Classical.choose_spec hi).2.2) (Classical.choose_spec hj).2.2

/-- For a finite group $G$ and a prime partition $\sigma$, `sigmaSet σ G` is finite. -/
theorem IsPrimePartition.finite_sigmaSet [Finite G] {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) : (sigmaSet σ G).Finite :=
  (hσ.finite_sigmaIndices (G := G)).image σ

end SigmaIndices

end Group

section SigmaIndicesMulEquiv

variable {ι : Type*} {G G' : Type*} [Group G] [Group G']

/-- Group isomorphisms preserve `Group.sigmaIndices`. -/
theorem MulEquiv.sigmaIndices_eq (e : G ≃* G') (σ : ι → Set ℕ) :
    Group.sigmaIndices σ G = Group.sigmaIndices σ G' := by
  ext i; simp only [Group.mem_sigmaIndices_iff, Nat.card_congr e.toEquiv]

/-- Group isomorphisms preserve `Group.sigmaSet`. -/
theorem MulEquiv.sigmaSet_eq (e : G ≃* G') (σ : ι → Set ℕ) :
    Group.sigmaSet σ G = Group.sigmaSet σ G' := by
  rw [Group.sigmaSet_def, Group.sigmaSet_def, e.sigmaIndices_eq]

end SigmaIndicesMulEquiv

namespace Nat

/-- A natural number $n$ is a *$\pi$-number* if $n \neq 0$ and every prime divisor of $n$ lies in
$\pi$. -/
def IsPiNumber (π : Set ℕ) (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π

theorem isPiNumber_def (π : Set ℕ) (n : ℕ) :
    IsPiNumber π n = (n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π) := by rfl

@[simp, grind =]
theorem isPiNumber_iff {π : Set ℕ} {n : ℕ} :
    IsPiNumber π n ↔ n ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ π := Iff.rfl

/-- Every $\pi$-number is non-zero. -/
theorem IsPiNumber.ne_zero {π : Set ℕ} {n : ℕ} (h : IsPiNumber π n) : n ≠ 0 := h.1

/-- Every $\pi$-number is strictly positive. -/
theorem IsPiNumber.pos {π : Set ℕ} {n : ℕ} (h : IsPiNumber π n) : 0 < n := Nat.pos_of_ne_zero h.1

/-- Every prime divisor of a $\pi$-number belongs to $\pi$. -/
theorem IsPiNumber.mem_of_prime_dvd {π : Set ℕ} {n p : ℕ} (h : IsPiNumber π n)
    (hp : p.Prime) (hdvd : p ∣ n) : p ∈ π := h.2 p hp hdvd

/-- Monotonicity of `Nat.IsPiNumber` in the prime set $\pi$. -/
theorem IsPiNumber.mono {π₁ π₂ : Set ℕ} {n : ℕ} (hsub : π₁ ⊆ π₂) (h : IsPiNumber π₁ n) :
    IsPiNumber π₂ n := ⟨h.1, fun p hp hdvd ↦ hsub (h.2 p hp hdvd)⟩

/-- $1$ is a $\pi$-number for every $\pi \subseteq \mathbb{N}$. -/
theorem IsPiNumber.one (π : Set ℕ) : IsPiNumber π 1 :=
  ⟨one_ne_zero, fun _ hp hdvd ↦ (hp.not_dvd_one hdvd).elim⟩

/-- Products of $\pi$-numbers are $\pi$-numbers. -/
theorem IsPiNumber.mul {π : Set ℕ} {m n : ℕ} (hm : IsPiNumber π m) (hn : IsPiNumber π n) :
    IsPiNumber π (m * n) :=
  ⟨mul_ne_zero hm.1 hn.1, fun p hp hdvd ↦ (hp.dvd_mul.mp hdvd).elim (hm.2 p hp) (hn.2 p hp)⟩

/-- Every divisor of a $\pi$-number is a $\pi$-number. -/
theorem IsPiNumber.of_dvd {π : Set ℕ} {m n : ℕ} (hn : IsPiNumber π n) (hdvd : m ∣ n) :
    IsPiNumber π m :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 hdvd, fun p hp hp_dvd ↦ hn.2 p hp (hp_dvd.trans hdvd)⟩

/-- A $\pi_1$-number that is also a $\pi_2$-number for disjoint $\pi_1, \pi_2$ equals $1$. -/
theorem IsPiNumber.eq_one_of_disjoint {π₁ π₂ : Set ℕ} {n : ℕ} (hdisj : Disjoint π₁ π₂)
    (h₁ : IsPiNumber π₁ n) (h₂ : IsPiNumber π₂ n) : n = 1 := by
  by_contra hn1
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  exact Set.disjoint_left.mp hdisj (h₁.2 n.minFac hp hdvd) (h₂.2 n.minFac hp hdvd)

/-- For disjoint sets $\pi_1, \pi_2$, any $\pi_1$-number and $\pi_2$-number are coprime. -/
theorem IsPiNumber.coprime_of_disjoint {π₁ π₂ : Set ℕ} {m n : ℕ} (hdisj : Disjoint π₁ π₂)
    (hm : IsPiNumber π₁ m) (hn : IsPiNumber π₂ n) : m.Coprime n :=
  Nat.coprime_iff_gcd_eq_one.mpr <| IsPiNumber.eq_one_of_disjoint hdisj
    (hm.of_dvd (Nat.gcd_dvd_left m n)) (hn.of_dvd (Nat.gcd_dvd_right m n))

end Nat

section PiNumberBridges

/-- A finite group $G$ is a $\pi$-group if and only if `Nat.card G` is a $\pi$-number. -/
theorem Group.isPiGroup_iff_isPiNumber_card {π : Set ℕ} {G : Type*} [Group G] [Finite G] :
    IsPiGroup π G ↔ Nat.IsPiNumber π (Nat.card G) :=
  ⟨fun hG ↦ ⟨Nat.card_pos.ne', isPiGroup_iff_prime_dvd_card.mp hG⟩,
    fun h ↦ isPiGroup_iff_prime_dvd_card.mpr h.2⟩

/-- The cardinality of any finite Hall $\pi$-subgroup is a $\pi$-number. -/
theorem Subgroup.IsHallPiSubgroup.isPiNumber_card {π : Set ℕ} {G : Type*} [Group G]
    {H : Subgroup G} [Finite H] (hH : H.IsHallPiSubgroup π) : Nat.IsPiNumber π (Nat.card H) :=
  Group.isPiGroup_iff_isPiNumber_card.mp hH.isPiGroup

/-- The index of any Hall $\pi$-subgroup is a $\pi^c$-number. -/
theorem Subgroup.IsHallPiSubgroup.isPiNumber_compl_index {π : Set ℕ} {G : Type*} [Group G]
    {H : Subgroup G} (hH : H.IsHallPiSubgroup π) : Nat.IsPiNumber πᶜ H.index :=
  ⟨hH.index_ne_zero, fun _ hp hdvd hpπ ↦ hH.not_dvd_index hp hpπ hdvd⟩

end PiNumberBridges

/-! ### 2. Gaschütz $\pi$-sylowizers (`Subgroup.IsPiSylowizer`) -/

namespace Subgroup

section PiSylowizer

variable {π : Set ℕ} {G G' : Type*} [Group G] [Group G']

/-- A subgroup $S \le G$ is a *$\pi$-sylowizer* (`Subgroup.IsPiSylowizer π R S`, Gaschütz 1971) of
$R \le G$ if $R$ is a Hall $\pi$-subgroup of $S$ and $S$ is maximal with this property. -/
def IsPiSylowizer (π : Set ℕ) (R S : Subgroup G) : Prop :=
  R ≤ S ∧ (R.subgroupOf S).IsHallPiSubgroup π ∧
    ∀ T : Subgroup G, S ≤ T → (R.subgroupOf T).IsHallPiSubgroup π → T = S

theorem isPiSylowizer_def (π : Set ℕ) (R S : Subgroup G) :
    IsPiSylowizer π R S = (R ≤ S ∧ (R.subgroupOf S).IsHallPiSubgroup π ∧
      ∀ T : Subgroup G, S ≤ T → (R.subgroupOf T).IsHallPiSubgroup π → T = S) := by rfl

@[simp, grind =]
theorem isPiSylowizer_iff {R S : Subgroup G} :
    IsPiSylowizer π R S ↔ R ≤ S ∧ (R.subgroupOf S).IsHallPiSubgroup π ∧
      ∀ T : Subgroup G, S ≤ T → (R.subgroupOf T).IsHallPiSubgroup π → T = S := Iff.rfl

/-- A $\pi$-sylowizer $S$ of $R$ contains $R$. -/
theorem IsPiSylowizer.le {R S : Subgroup G} (h : IsPiSylowizer π R S) : R ≤ S := h.1

/-- If $S$ is a $\pi$-sylowizer of $R$, then `R.subgroupOf S` is a Hall $\pi$-subgroup of $S$. -/
theorem IsPiSylowizer.isHallPiSubgroup {R S : Subgroup G} (h : IsPiSylowizer π R S) :
    (R.subgroupOf S).IsHallPiSubgroup π := h.2.1

/-- Any subgroup $R$ admitting a $\pi$-sylowizer $S$ is a $\pi$-group. -/
theorem IsPiSylowizer.isPiGroup {R S : Subgroup G} (h : IsPiSylowizer π R S) : IsPiGroup π R :=
  h.isHallPiSubgroup.isPiGroup.of_equiv (subgroupOfEquivOfLe h.le)

/-- Maximality of a $\pi$-sylowizer: if $S \le T$ and `R.subgroupOf T` is a Hall $\pi$-subgroup of
$T$, then $T = S$. -/
theorem IsPiSylowizer.eq_of_le {R S T : Subgroup G} (h : IsPiSylowizer π R S) (hST : S ≤ T)
    (hT : (R.subgroupOf T).IsHallPiSubgroup π) : T = S := h.2.2 T hST hT

private lemma map_subgroupMap_subgroupOf (e : G ≃* G') {A B : Subgroup G} (hle : A ≤ B) :
    (A.subgroupOf B).map (e.subgroupMap B).toMonoidHom =
      (A.map e.toMonoidHom).subgroupOf (B.map e.toMonoidHom) := by
  ext y
  exact ⟨fun ⟨x, hxA, hy⟩ ↦ hy ▸ ⟨x.val, hxA, rfl⟩,
    fun ⟨a, haA, hay⟩ ↦ ⟨⟨a, hle haA⟩, haA, Subtype.ext hay⟩⟩

/-- Group isomorphisms transport $\pi$-sylowizers. -/
theorem IsPiSylowizer.map_mulEquiv {R S : Subgroup G} (h : IsPiSylowizer π R S) (e : G ≃* G') :
    IsPiSylowizer π (R.map e.toMonoidHom) (S.map e.toMonoidHom) := by
  have hcomp_G : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  have hcomp_G' : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G' := by
    ext y; exact e.apply_symm_apply y
  refine ⟨map_mono h.le, ?_, fun T' hST' hRT' ↦ ?_⟩
  · rw [← map_subgroupMap_subgroupOf e h.le]
    exact h.isHallPiSubgroup.map_mulEquiv (e.subgroupMap S)
  · have hST : S ≤ T'.map e.symm.toMonoidHom := by
      have hm := map_mono (f := e.symm.toMonoidHom) hST'
      rwa [map_map, hcomp_G, map_id] at hm
    have hRT'le : R.map e.toMonoidHom ≤ T' := (map_mono h.le).trans hST'
    have hRT : (R.subgroupOf (T'.map e.symm.toMonoidHom)).IsHallPiSubgroup π := by
      have hm := hRT'.map_mulEquiv (e.symm.subgroupMap T')
      rw [map_subgroupMap_subgroupOf e.symm hRT'le, map_map, hcomp_G, map_id] at hm
      exact hm
    have heq := congrArg (map e.toMonoidHom) (h.eq_of_le hST hRT)
    rwa [map_map, hcomp_G', map_id] at heq

/-- Equivalence invariance of `Subgroup.IsPiSylowizer` under `MulEquiv`. -/
theorem isPiSylowizer_map_mulEquiv_iff (e : G ≃* G') {R S : Subgroup G} :
    IsPiSylowizer π (R.map e.toMonoidHom) (S.map e.toMonoidHom) ↔ IsPiSylowizer π R S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  rwa [map_map, map_map, hcomp, map_id, map_id] at hm

/-- Conjugation preserves $\pi$-sylowizers. -/
theorem IsPiSylowizer.conj_smul {R S : Subgroup G} (h : IsPiSylowizer π R S) (g : G) :
    IsPiSylowizer π (MulAut.conj g • R) (MulAut.conj g • S) := h.map_mulEquiv (MulAut.conj g)

/-- For $R \le T \le G$ in finite $G$ with `IsPiGroup π R`, `R.subgroupOf T` is a Hall
$\pi$-subgroup of $T$ if and only if `R.relIndex T` is a $\pi^c$-number. -/
theorem isHallPiSubgroup_subgroupOf_iff_finite [Finite G] {R T : Subgroup G} (hle : R ≤ T)
    (hR : IsPiGroup π R) :
    (R.subgroupOf T).IsHallPiSubgroup π ↔ Nat.IsPiNumber πᶜ (R.relIndex T) := by
  rw [isHallPiSubgroup_iff_of_finite, Nat.isPiNumber_iff]
  have hR_sub : IsPiGroup π ↥(R.subgroupOf T) := hR.of_equiv (subgroupOfEquivOfLe hle).symm
  exact ⟨fun ⟨_, hndvd⟩ ↦ ⟨(R.subgroupOf T).index_ne_zero_of_finite,
    fun p hp hdvd hpπ ↦ hndvd p hp hpπ hdvd⟩,
    fun ⟨_, hmem⟩ ↦ ⟨hR_sub, fun p hp hpπ hdvd ↦ hmem p hp hdvd hpπ⟩⟩

/-- In a finite group $G$, if $R \le T \le G$ and `R.subgroupOf T` is a Hall $\pi$-subgroup of $T$,
then there exists a $\pi$-sylowizer $S$ of $R$ in $G$ with $T \le S$. -/
theorem exists_isPiSylowizer_ge [Finite G] {R T : Subgroup G} (hle : R ≤ T)
    (hRT : (R.subgroupOf T).IsHallPiSubgroup π) :
    ∃ S : Subgroup G, T ≤ S ∧ IsPiSylowizer π R S := by
  let 𝒜 : Set (Subgroup G) := {U : Subgroup G | T ≤ U ∧ (R.subgroupOf U).IsHallPiSubgroup π}
  have hne : 𝒜.Nonempty := ⟨T, le_rfl, hRT⟩
  have hwf : WellFounded ((· > ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let S : Subgroup G := hwf.min 𝒜 hne
  have hS_mem : S ∈ 𝒜 := hwf.min_mem 𝒜 hne
  refine ⟨S, hS_mem.1, hle.trans hS_mem.1, hS_mem.2, fun U hSU hRU ↦ ?_⟩
  by_contra hne_US
  exact hwf.not_lt_min 𝒜 ⟨hS_mem.1.trans hSU, hRU⟩ (lt_of_le_of_ne hSU (Ne.symm hne_US))

/-- Every $\pi$-subgroup $R$ of a finite group $G$ possesses at least one $\pi$-sylowizer in $G$. -/
theorem exists_isPiSylowizer [Finite G] {R : Subgroup G} (hR : IsPiGroup π R) :
    ∃ S : Subgroup G, IsPiSylowizer π R S := by
  have hRR : (R.subgroupOf R).IsHallPiSubgroup π :=
    (isHallPiSubgroup_subgroupOf_iff_finite le_rfl hR).mpr
      (by rw [relIndex_self]; exact Nat.IsPiNumber.one πᶜ)
  obtain ⟨S, _, hS⟩ := exists_isPiSylowizer_ge le_rfl hRR
  exact ⟨S, hS⟩

end PiSylowizer

/-! ### 3. Complete Hall $\sigma$-sets, $\sigma$-full groups, and Sylow type -/

section CompleteHallSigmaSet

variable {ι : Type*} {π : Set ℕ} {G G' : Type*} [Group G] [Group G']

/-- Surjective group homomorphisms preserve Hall $\pi$-subgroups. -/
theorem IsHallPiSubgroup.map_of_surjective {H : Subgroup G} (hH : H.IsHallPiSubgroup π)
    {f : G →* G'} (hf : Function.Surjective f) : (H.map f).IsHallPiSubgroup π := by
  have hdvd : (H.map f).index ∣ H.index := H.index_map_dvd hf
  exact ⟨hH.isPiGroup.map f, ne_zero_of_dvd_ne_zero hH.index_ne_zero hdvd,
    fun _ hp hpπ hp_dvd ↦ hH.not_dvd_index hp hpπ (hp_dvd.trans hdvd)⟩

/-- If $E \trianglelefteq G$ and $H \le G$ is a Hall $\pi$-subgroup of $G$, then
`(H ⊓ E).subgroupOf E` is a Hall $\pi$-subgroup of $E$. -/
theorem IsHallPiSubgroup.subgroupOf_inf_normal {H : Subgroup G} (hH : H.IsHallPiSubgroup π)
    (E : Subgroup G) [E.Normal] : ((H ⊓ E).subgroupOf E).IsHallPiSubgroup π := by
  have hidx_eq : ((H ⊓ E).subgroupOf E).index = H.relIndex (H ⊔ E) := by
    rw [inf_subgroupOf_right]
    exact (relIndex_sup_of_le_normalizer le_normalizer_of_normal).symm
  have hdvd : ((H ⊓ E).subgroupOf E).index ∣ H.index :=
    hidx_eq ▸ relIndex_dvd_index_of_le (le_sup_left : H ≤ H ⊔ E)
  have hpi : IsPiGroup π ↥((H ⊓ E).subgroupOf E) :=
    (hH.isPiGroup.to_le inf_le_left).of_equiv (subgroupOfEquivOfLe inf_le_right).symm
  exact ⟨hpi, ne_zero_of_dvd_ne_zero hH.index_ne_zero hdvd,
    fun _ hp hpπ hp_dvd ↦ hH.not_dvd_index hp hpπ (hp_dvd.trans hdvd)⟩

/-- Any Hall $\sigma(i)$-subgroup at $i \in \mathrm{Group.sigmaIndices}\;\sigma\;G$ is nontrivial
($H \neq \bot$). -/
theorem IsHallPiSubgroup.ne_bot_of_mem_sigmaIndices {σ : ι → Set ℕ} {i : ι}
    {H : Subgroup G} (hi : i ∈ Group.sigmaIndices σ G) (hH : H.IsHallPiSubgroup (σ i)) :
    H ≠ ⊥ := by
  obtain ⟨p, hp, hdvd, hpσ⟩ := hi
  rintro rfl
  exact hH.not_dvd_index hp hpσ (by rwa [index_bot])

/-- In finite $G$, if $H \neq \bot$ is a Hall $\sigma(i)$-subgroup of $G$, then
$i \in \mathrm{Group.sigmaIndices}\;\sigma\;G$. -/
theorem IsHallPiSubgroup.mem_sigmaIndices_of_ne_bot [Finite G] {σ : ι → Set ℕ} {i : ι}
    {H : Subgroup G} (hH : H.IsHallPiSubgroup (σ i)) (hne : H ≠ ⊥) :
    i ∈ Group.sigmaIndices σ G := by
  have h1 : 1 < Nat.card H := (H.one_lt_card_iff_ne_bot).mpr hne
  let p := (Nat.card H).minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have hdvdH : p ∣ Nat.card H := Nat.minFac_dvd (Nat.card H)
  exact ⟨p, hp, hdvdH.trans H.card_subgroup_dvd_card,
    (isPiGroup_iff_prime_dvd_card.mp hH.isPiGroup) p hp hdvdH⟩

private lemma eq_index_of_isHallPiSubgroup_ne_bot [Finite G] {σ : ι → Set ℕ}
    (hσ : Group.IsPrimePartition σ) {i j : ι} {H : Subgroup G}
    (hi : H.IsHallPiSubgroup (σ i)) (hj : H.IsHallPiSubgroup (σ j)) (hne : H ≠ ⊥) : i = j := by
  have h1 : 1 < Nat.card H := (H.one_lt_card_iff_ne_bot).mpr hne
  let p := (Nat.card H).minFac
  have hp : p.Prime := Nat.minFac_prime h1.ne'
  have hdvdH : p ∣ Nat.card H := Nat.minFac_dvd (Nat.card H)
  exact hσ.eq_of_mem
    ((isPiGroup_iff_prime_dvd_card.mp hi.isPiGroup) p hp hdvdH)
    ((isPiGroup_iff_prime_dvd_card.mp hj.isPiGroup) p hp hdvdH)

/-- A set $\mathcal{H}$ of subgroups of $G$ is a *complete Hall $\sigma$-set* (Skiba 2015) if each
$i \in \mathrm{Group.sigmaIndices}\;\sigma\;G$ has a unique Hall $\sigma(i)$-representative in
$\mathcal{H}$ and every nontrivial $H \in \mathcal{H}$ ($H \neq \bot$) is a Hall
$\sigma(i)$-subgroup for some active $i$. -/
def IsCompleteHallSigmaSet (σ : ι → Set ℕ) (ℋ : Set (Subgroup G)) : Prop :=
  (∀ i ∈ Group.sigmaIndices σ G, ∃! H ∈ ℋ, H.IsHallPiSubgroup (σ i)) ∧
    ∀ H ∈ ℋ, H ≠ ⊥ → ∃ i ∈ Group.sigmaIndices σ G, H.IsHallPiSubgroup (σ i)

theorem isCompleteHallSigmaSet_def (σ : ι → Set ℕ) (ℋ : Set (Subgroup G)) :
    IsCompleteHallSigmaSet σ ℋ =
      ((∀ i ∈ Group.sigmaIndices σ G, ∃! H ∈ ℋ, H.IsHallPiSubgroup (σ i)) ∧
        ∀ H ∈ ℋ, H ≠ ⊥ → ∃ i ∈ Group.sigmaIndices σ G, H.IsHallPiSubgroup (σ i)) := by rfl

@[simp, grind =]
theorem isCompleteHallSigmaSet_iff {σ : ι → Set ℕ} {ℋ : Set (Subgroup G)} :
    IsCompleteHallSigmaSet σ ℋ ↔
      (∀ i ∈ Group.sigmaIndices σ G, ∃! H ∈ ℋ, H.IsHallPiSubgroup (σ i)) ∧
      ∀ H ∈ ℋ, H ≠ ⊥ → ∃ i ∈ Group.sigmaIndices σ G, H.IsHallPiSubgroup (σ i) := Iff.rfl

/-- Removing the trivial subgroup `⊥` preserves `Subgroup.IsCompleteHallSigmaSet`. -/
theorem isCompleteHallSigmaSet_diff_bot_iff {σ : ι → Set ℕ} {ℋ : Set (Subgroup G)} :
    IsCompleteHallSigmaSet σ (ℋ \ {⊥}) ↔ IsCompleteHallSigmaSet σ ℋ := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun H hH hne ↦ h.2 H ⟨hH, hne⟩ hne⟩,
    fun h ↦ ⟨fun i hi ↦ ?_, fun H hH hne ↦ h.2 H hH.1 hne⟩⟩
  · obtain ⟨H, ⟨⟨hH_mem, _⟩, hH_hall⟩, hH_uniq⟩ := h.1 i hi
    refine ⟨H, ⟨hH_mem, hH_hall⟩, fun K ⟨hK_mem, hK_hall⟩ ↦ ?_⟩
    exact hH_uniq K ⟨⟨hK_mem, hK_hall.ne_bot_of_mem_sigmaIndices hi⟩, hK_hall⟩
  · obtain ⟨H, ⟨hH_mem, hH_hall⟩, hH_uniq⟩ := h.1 i hi
    exact ⟨H, ⟨⟨hH_mem, hH_hall.ne_bot_of_mem_sigmaIndices hi⟩, hH_hall⟩,
      fun K ⟨⟨hK_mem, _⟩, hK_hall⟩ ↦ hH_uniq K ⟨hK_mem, hK_hall⟩⟩

/-- Uniqueness of Hall $\sigma(i)$-representatives in $\mathcal{H}$ at $i \in
\mathrm{Group.sigmaIndices}\;\sigma\;G$. -/
theorem IsCompleteHallSigmaSet.eq_of_mem_sigmaIndices {σ : ι → Set ℕ} {ℋ : Set (Subgroup G)}
    (hℋ : IsCompleteHallSigmaSet σ ℋ) {i : ι} (hi : i ∈ Group.sigmaIndices σ G)
    {H₁ H₂ : Subgroup G} (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ)
    (hHall₁ : H₁.IsHallPiSubgroup (σ i)) (hHall₂ : H₂.IsHallPiSubgroup (σ i)) : H₁ = H₂ :=
  (hℋ.1 i hi).unique ⟨h₁, hHall₁⟩ ⟨h₂, hHall₂⟩

/-- In finite $G$, any two members of a complete Hall $\sigma$-set that are Hall
$\sigma(i)$-subgroups coincide. -/
theorem IsCompleteHallSigmaSet.eq_of_isHallPiSubgroup [Finite G] {σ : ι → Set ℕ}
    {ℋ : Set (Subgroup G)} (hℋ : IsCompleteHallSigmaSet σ ℋ) {i : ι}
    {H₁ H₂ : Subgroup G} (h₁ : H₁ ∈ ℋ) (h₂ : H₂ ∈ ℋ)
    (hHall₁ : H₁.IsHallPiSubgroup (σ i)) (hHall₂ : H₂.IsHallPiSubgroup (σ i)) : H₁ = H₂ := by
  by_cases h₁_bot : H₁ = ⊥
  · by_cases h₂_bot : H₂ = ⊥
    · exact h₁_bot.trans h₂_bot.symm
    · exact (hHall₁.ne_bot_of_mem_sigmaIndices
        (hHall₂.mem_sigmaIndices_of_ne_bot h₂_bot) h₁_bot).elim
  · exact hℋ.eq_of_mem_sigmaIndices
      (hHall₁.mem_sigmaIndices_of_ne_bot h₁_bot) h₁ h₂ hHall₁ hHall₂

/-- Group isomorphisms transport complete Hall $\sigma$-sets. -/
theorem IsCompleteHallSigmaSet.map_mulEquiv {σ : ι → Set ℕ} {ℋ : Set (Subgroup G)}
    (hℋ : IsCompleteHallSigmaSet σ ℋ) (e : G ≃* G') :
    IsCompleteHallSigmaSet σ (map e.toMonoidHom '' ℋ) := by
  rw [isCompleteHallSigmaSet_iff, ← e.sigmaIndices_eq σ]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · obtain ⟨H, ⟨hH_mem, hH_hall⟩, hH_uniq⟩ := hℋ.1 i hi
    refine ⟨H.map e.toMonoidHom, ⟨⟨H, hH_mem, rfl⟩, hH_hall.map_mulEquiv e⟩, ?_⟩
    rintro _ ⟨⟨K, hK_mem, rfl⟩, hK_hall⟩
    exact congrArg (map e.toMonoidHom)
      (hH_uniq K ⟨hK_mem, (isHallPiSubgroup_map_mulEquiv_iff e).mp hK_hall⟩)
  · rintro _ ⟨H, hH_mem, rfl⟩ hHe_ne
    have hH_ne : H ≠ ⊥ := fun hbot ↦ hHe_ne (by simp [hbot])
    obtain ⟨i, hi, hH_hall⟩ := hℋ.2 H hH_mem hH_ne
    exact ⟨i, hi, hH_hall.map_mulEquiv e⟩

/-- Equivalence invariance of `Subgroup.IsCompleteHallSigmaSet` under `MulEquiv`. -/
theorem isCompleteHallSigmaSet_map_mulEquiv_iff (e : G ≃* G') {σ : ι → Set ℕ}
    {ℋ : Set (Subgroup G)} :
    IsCompleteHallSigmaSet σ (map e.toMonoidHom '' ℋ) ↔ IsCompleteHallSigmaSet σ ℋ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  have himg : map e.symm.toMonoidHom '' (map e.toMonoidHom '' ℋ) = ℋ := by
    rw [← Set.image_comp]
    have hid : map e.symm.toMonoidHom ∘ map e.toMonoidHom = id :=
      funext fun H ↦ by rw [Function.comp_apply, map_map, hcomp, map_id]; rfl
    rw [hid, Set.image_id]
  rwa [himg] at hm

/-- **Quotient preservation of complete Hall $\sigma$-sets**: for finite $G$, prime partition
$\sigma$, and $N \trianglelefteq G$, `{H.map (QuotientGroup.mk' N) | H ∈ ℋ}` is a complete Hall
$\sigma$-set of $G / N$. -/
theorem IsCompleteHallSigmaSet.map_quotient [Finite G] {σ : ι → Set ℕ}
    (hσ : Group.IsPrimePartition σ) {ℋ : Set (Subgroup G)} (hℋ : IsCompleteHallSigmaSet σ ℋ)
    (N : Subgroup G) [N.Normal] :
    IsCompleteHallSigmaSet σ {H.map (QuotientGroup.mk' N) | H ∈ ℋ} := by
  let q := QuotientGroup.mk' N
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hiG : i ∈ Group.sigmaIndices σ G := Group.sigmaIndices_quotient_subset σ N hi
    obtain ⟨H, ⟨hH_mem, hH_hall⟩, hH_uniq⟩ := hℋ.1 i hiG
    have hq_hall : (H.map q).IsHallPiSubgroup (σ i) := hH_hall.map_quotient N
    refine ⟨H.map q, ⟨⟨H, hH_mem, rfl⟩, hq_hall⟩, ?_⟩
    rintro _ ⟨⟨K, hK_mem, rfl⟩, hKq_hall⟩
    have hKq_ne : K.map q ≠ ⊥ := hKq_hall.ne_bot_of_mem_sigmaIndices hi
    have hK_ne : K ≠ ⊥ := fun hbot ↦ hKq_ne (by simp [hbot])
    obtain ⟨j, _, hK_hall⟩ := hℋ.2 K hK_mem hK_ne
    have hji : j = i :=
      eq_index_of_isHallPiSubgroup_ne_bot hσ (hK_hall.map_quotient N) hKq_hall hKq_ne
    exact congrArg (map q) (hH_uniq K ⟨hK_mem, hji ▸ hK_hall⟩)
  · rintro _ ⟨H, hH_mem, rfl⟩ hHq_ne
    have hH_ne : H ≠ ⊥ := fun hbot ↦ hHq_ne (by simp [hbot])
    obtain ⟨i, _, hH_hall⟩ := hℋ.2 H hH_mem hH_ne
    have hq_hall : (H.map q).IsHallPiSubgroup (σ i) := hH_hall.map_quotient N
    exact ⟨i, hq_hall.mem_sigmaIndices_of_ne_bot hHq_ne, hq_hall⟩

/-- **Normal-subgroup preservation of complete Hall $\sigma$-sets**: for finite $G$, prime partition
$\sigma$, and $E \trianglelefteq G$, `{(H ⊓ E).subgroupOf E | H ∈ ℋ}` is a complete Hall
$\sigma$-set of $E$. -/
theorem IsCompleteHallSigmaSet.inf_normal [Finite G] {σ : ι → Set ℕ}
    (hσ : Group.IsPrimePartition σ) {ℋ : Set (Subgroup G)} (hℋ : IsCompleteHallSigmaSet σ ℋ)
    (E : Subgroup G) [E.Normal] :
    IsCompleteHallSigmaSet σ {(H ⊓ E).subgroupOf E | H ∈ ℋ} := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hiG : i ∈ Group.sigmaIndices σ G := Group.sigmaIndices_subgroup_subset σ E hi
    obtain ⟨H, ⟨hH_mem, hH_hall⟩, hH_uniq⟩ := hℋ.1 i hiG
    have hE_hall : ((H ⊓ E).subgroupOf E).IsHallPiSubgroup (σ i) := hH_hall.subgroupOf_inf_normal E
    refine ⟨(H ⊓ E).subgroupOf E, ⟨⟨H, hH_mem, rfl⟩, hE_hall⟩, ?_⟩
    rintro _ ⟨⟨K, hK_mem, rfl⟩, hKE_hall⟩
    have hKE_ne : (K ⊓ E).subgroupOf E ≠ ⊥ := hKE_hall.ne_bot_of_mem_sigmaIndices hi
    have hK_ne : K ≠ ⊥ := fun hbot ↦ hKE_ne (by simp [hbot])
    obtain ⟨j, _, hK_hall⟩ := hℋ.2 K hK_mem hK_ne
    have hji : j = i :=
      eq_index_of_isHallPiSubgroup_ne_bot hσ (hK_hall.subgroupOf_inf_normal E) hKE_hall hKE_ne
    exact congrArg (fun L : Subgroup G ↦ (L ⊓ E).subgroupOf E)
      (hH_uniq K ⟨hK_mem, hji ▸ hK_hall⟩)
  · rintro _ ⟨H, hH_mem, rfl⟩ hHE_ne
    have hH_ne : H ≠ ⊥ := fun hbot ↦ hHE_ne (by simp [hbot])
    obtain ⟨i, _, hH_hall⟩ := hℋ.2 H hH_mem hH_ne
    have hE_hall : ((H ⊓ E).subgroupOf E).IsHallPiSubgroup (σ i) := hH_hall.subgroupOf_inf_normal E
    exact ⟨i, hE_hall.mem_sigmaIndices_of_ne_bot hHE_ne, hE_hall⟩

end CompleteHallSigmaSet

end Subgroup

namespace Group

/-- A group $G$ is *$\sigma$-full* (Skiba 2015) if it possesses a complete Hall $\sigma$-set. -/
def IsSigmaFull {ι : Type*} (σ : ι → Set ℕ) (G : Type*) [Group G] : Prop :=
  ∃ ℋ : Set (Subgroup G), Subgroup.IsCompleteHallSigmaSet σ ℋ

theorem isSigmaFull_def {ι : Type*} (σ : ι → Set ℕ) (G : Type*) [Group G] :
    IsSigmaFull σ G = ∃ ℋ : Set (Subgroup G), Subgroup.IsCompleteHallSigmaSet σ ℋ := by rfl

/-- A group $G$ is *$\sigma$-full of Sylow type* (Skiba 2015) if every subgroup $K \le G$ satisfies
`Group.SatisfiesPiSylow (σ i) K` for every $i \in \iota$. -/
def IsSigmaFullOfSylowType {ι : Type*} (σ : ι → Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ (i : ι) (K : Subgroup G), SatisfiesPiSylow (σ i) K

theorem isSigmaFullOfSylowType_def {ι : Type*} (σ : ι → Set ℕ) (G : Type*) [Group G] :
    IsSigmaFullOfSylowType σ G = ∀ (i : ι) (K : Subgroup G), SatisfiesPiSylow (σ i) K := by rfl

section SigmaFull

variable {ι : Type*} {G G' : Type*} [Group G] [Group G']

@[simp, grind =]
theorem isSigmaFull_iff {σ : ι → Set ℕ} :
    IsSigmaFull σ G ↔ ∃ ℋ : Set (Subgroup G), Subgroup.IsCompleteHallSigmaSet σ ℋ := Iff.rfl

/-- For finite $G$ and prime partition $\sigma$, $G$ is $\sigma$-full iff $G$ admits a Hall
$\sigma(i)$-subgroup for every $i \in \mathrm{sigmaIndices}\;\sigma\;G$. -/
theorem isSigmaFull_iff_forall_exists [Finite G] {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) :
    IsSigmaFull σ G ↔ ∀ i ∈ sigmaIndices σ G, ∃ H : Subgroup G, H.IsHallPiSubgroup (σ i) := by
  refine ⟨fun ⟨_, hℋ⟩ i hi ↦ let ⟨H, ⟨_, hH⟩, _⟩ := hℋ.1 i hi; ⟨H, hH⟩, fun hall ↦ ?_⟩
  let chooseH : ∀ i ∈ sigmaIndices σ G, Subgroup G := fun i hi ↦ Classical.choose (hall i hi)
  have hchoose : ∀ (i : ι) (hi : i ∈ sigmaIndices σ G), (chooseH i hi).IsHallPiSubgroup (σ i) :=
    fun i hi ↦ Classical.choose_spec (hall i hi)
  let ℋ : Set (Subgroup G) :=
    {H : Subgroup G | ∃ (i : ι) (hi : i ∈ sigmaIndices σ G), chooseH i hi = H}
  refine ⟨ℋ, fun i hi ↦ ⟨chooseH i hi, ⟨⟨i, hi, rfl⟩, hchoose i hi⟩, ?_⟩, ?_⟩
  · rintro _ ⟨⟨j, hj, rfl⟩, hHall_i⟩
    have hji : j = i := Subgroup.eq_index_of_isHallPiSubgroup_ne_bot hσ
      (hchoose j hj) hHall_i ((hchoose j hj).ne_bot_of_mem_sigmaIndices hj)
    subst hji; rfl
  · rintro _ ⟨i, hi, rfl⟩ _; exact ⟨i, hi, hchoose i hi⟩

/-- Quotients of finite $\sigma$-full groups under a prime partition $\sigma$ are $\sigma$-full. -/
theorem IsSigmaFull.quotient [Finite G] {σ : ι → Set ℕ} (hσ : IsPrimePartition σ)
    (hG : IsSigmaFull σ G) (N : Subgroup G) [N.Normal] : IsSigmaFull σ (G ⧸ N) :=
  let ⟨_, hℋ⟩ := hG; ⟨_, hℋ.map_quotient hσ N⟩

/-- Normal subgroups of finite $\sigma$-full groups under a prime partition $\sigma$ are
$\sigma$-full. -/
theorem IsSigmaFull.normal_subgroup [Finite G] {σ : ι → Set ℕ} (hσ : IsPrimePartition σ)
    (hG : IsSigmaFull σ G) (E : Subgroup G) [E.Normal] : IsSigmaFull σ E :=
  let ⟨_, hℋ⟩ := hG; ⟨_, hℋ.inf_normal hσ E⟩

@[simp, grind =]
theorem isSigmaFullOfSylowType_iff {σ : ι → Set ℕ} :
    IsSigmaFullOfSylowType σ G ↔ ∀ (i : ι) (K : Subgroup G), SatisfiesPiSylow (σ i) K := Iff.rfl

/-- If $G$ is $\sigma$-full of Sylow type, then $G$ itself satisfies `SatisfiesPiSylow (σ i) G`. -/
theorem IsSigmaFullOfSylowType.satisfiesPiSylow {σ : ι → Set ℕ} (hG : IsSigmaFullOfSylowType σ G)
    (i : ι) : SatisfiesPiSylow (σ i) G :=
  Subgroup.topEquiv.satisfiesPiSylow_congr.mp (hG i ⊤)

/-- Every finite group that is $\sigma$-full of Sylow type for a prime partition $\sigma$ is
$\sigma$-full. -/
theorem IsSigmaFullOfSylowType.isSigmaFull [Finite G] {σ : ι → Set ℕ} (hσ : IsPrimePartition σ)
    (hG : IsSigmaFullOfSylowType σ G) : IsSigmaFull σ G :=
  (isSigmaFull_iff_forall_exists hσ).mpr fun i _ ↦ (hG.satisfiesPiSylow i).exists_isHallPiSubgroup

/-- Every subgroup $K \le G$ of a group $G$ that is $\sigma$-full of Sylow type is itself
$\sigma$-full of Sylow type. -/
theorem IsSigmaFullOfSylowType.subgroup {σ : ι → Set ℕ} (hG : IsSigmaFullOfSylowType σ G)
    (K : Subgroup G) : IsSigmaFullOfSylowType σ K :=
  fun i L ↦ (L.equivMapOfInjective K.subtype K.subtype_injective).satisfiesPiSylow_congr.mpr
    (hG i (L.map K.subtype))

private lemma conj_smul_map_hom {A B : Type*} [Group A] [Group B] (f : A →* B) (a : A)
    (K : Subgroup A) : MulAut.conj (f a) • K.map f = (MulAut.conj a • K).map f := by
  change Subgroup.map (MulAut.conj (f a)).toMonoidHom (K.map f) =
    Subgroup.map f (Subgroup.map (MulAut.conj a).toMonoidHom K)
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1; ext x; simp [MulAut.conj_apply]

private lemma satisfiesPiSylow_of_surjective_of_forall_subgroup {π : Set ℕ}
    {A B : Type*} [Group A] [Finite A] [Group B]
    (hA : ∀ K : Subgroup A, SatisfiesPiSylow π K) (f : A →* B) (hf : Function.Surjective f) :
    SatisfiesPiSylow π B := by
  have : Finite B := Finite.of_surjective f hf
  have hA_top : SatisfiesPiSylow π A := Subgroup.topEquiv.satisfiesPiSylow_congr.mp (hA ⊤)
  have hlift : ∀ K' : Subgroup B, IsPiGroup π K' →
      ∃ H₀ : Subgroup A, H₀.IsHallPiSubgroup π ∧ K' ≤ H₀.map f := by
    intro K' hK'
    let M : Subgroup A := K'.comap f
    obtain ⟨R₀, hR₀⟩ := (hA M).exists_isHallPiSubgroup
    let fM : M →* K' := (f.domRestrict M).codRestrict K' fun x ↦ x.property
    have hfM : Function.Surjective fM := fun ⟨y, hy⟩ ↦
      let ⟨x, hx⟩ := hf y; ⟨⟨x, show f x ∈ K' from hx.symm ▸ hy⟩, Subtype.ext hx⟩
    have hmap_top : R₀.map fM = ⊤ := by
      by_contra hne_top
      have hidx_ne1 : (R₀.map fM).index ≠ 1 := mt Subgroup.index_eq_one.mp hne_top
      let p := (R₀.map fM).index.minFac
      have hp : p.Prime := Nat.minFac_prime hidx_ne1
      have hdvd_map : p ∣ (R₀.map fM).index := Nat.minFac_dvd (R₀.map fM).index
      have hdvd_card : p ∣ Nat.card K' := hdvd_map.trans (R₀.map fM).index_dvd_card
      have hpπ : p ∈ π := (isPiGroup_iff_prime_dvd_card.mp hK') p hp hdvd_card
      exact hR₀.not_dvd_index hp hpπ (hdvd_map.trans (R₀.index_map_dvd hfM))
    let R : Subgroup A := R₀.map M.subtype
    have hR_pi : IsPiGroup π R :=
      hR₀.isPiGroup.of_equiv (R₀.equivMapOfInjective M.subtype M.subtype_injective)
    obtain ⟨H₀, hH₀, hRH₀⟩ := hA_top.exists_le_isHallPiSubgroup hR_pi
    refine ⟨H₀, hH₀, fun y hy ↦ ?_⟩
    have hy_top : (⟨y, hy⟩ : K') ∈ R₀.map fM := hmap_top ▸ Subgroup.mem_top _
    obtain ⟨x, hxR₀, hfx⟩ := Subgroup.mem_map.mp hy_top
    exact Subgroup.mem_map.mpr ⟨x.val, hRH₀ (Subgroup.mem_map_of_mem M.subtype hxR₀),
      congrArg Subtype.val hfx⟩
  refine ⟨fun K' hK' ↦ ?_, fun H₁' H₂' h₁' h₂' ↦ ?_⟩
  · obtain ⟨H₀, hH₀, hle⟩ := hlift K' hK'
    exact ⟨H₀.map f, hH₀.map_of_surjective hf, hle⟩
  · obtain ⟨H₁, hH₁, hle₁⟩ := hlift H₁' h₁'.isPiGroup
    obtain ⟨H₂, hH₂, hle₂⟩ := hlift H₂' h₂'.isPiGroup
    have heq₁ : H₁' = H₁.map f :=
      Subgroup.eq_of_le_of_card_ge hle₁ (((hH₁.map_of_surjective hf).natCard_eq h₁').le)
    have heq₂ : H₂' = H₂.map f :=
      Subgroup.eq_of_le_of_card_ge hle₂ (((hH₂.map_of_surjective hf).natCard_eq h₂').le)
    obtain ⟨g, hg⟩ := hA_top.exists_conj_eq hH₁ hH₂
    exact ⟨f g, by rw [heq₁, heq₂, conj_smul_map_hom, hg]⟩

/-- Surjective homomorphic images of finite groups that are $\sigma$-full of Sylow type remain
$\sigma$-full of Sylow type. -/
theorem IsSigmaFullOfSylowType.of_surjective [Finite G] {σ : ι → Set ℕ}
    (hG : IsSigmaFullOfSylowType σ G) (f : G →* G') (hf : Function.Surjective f) :
    IsSigmaFullOfSylowType σ G' := by
  intro i L
  let M : Subgroup G := L.comap f
  let fM : M →* L := (f.domRestrict M).codRestrict L fun x ↦ x.property
  have hfM : Function.Surjective fM := fun ⟨y, hy⟩ ↦
    let ⟨x, hx⟩ := hf y; ⟨⟨x, show f x ∈ L from hx.symm ▸ hy⟩, Subtype.ext hx⟩
  exact satisfiesPiSylow_of_surjective_of_forall_subgroup ((hG.subgroup M) i) fM hfM

/-- Every quotient $G / N$ of a finite group $G$ that is $\sigma$-full of Sylow type is
$\sigma$-full of Sylow type. -/
theorem IsSigmaFullOfSylowType.quotient [Finite G] {σ : ι → Set ℕ}
    (hG : IsSigmaFullOfSylowType σ G) (N : Subgroup G) [N.Normal] :
    IsSigmaFullOfSylowType σ (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- **Philip Hall's Theorem for $\sigma$-full groups of Sylow type**: every finite solvable group is
$\sigma$-full of Sylow type for every family $\sigma : \iota \to \mathrm{Set}\;\mathbb{N}$. -/
theorem IsSolvable.isSigmaFullOfSylowType [Finite G] [IsSolvable G] (σ : ι → Set ℕ) :
    IsSigmaFullOfSylowType σ G :=
  fun i K ↦ IsSolvable.satisfiesPiSylow (G := K) (σ i)

end SigmaFull

end Group

namespace MulEquiv

/-- Group isomorphisms preserve `Group.IsSigmaFull`. -/
theorem isSigmaFull_congr {ι : Type*} {σ : ι → Set ℕ} {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') : Group.IsSigmaFull σ G ↔ Group.IsSigmaFull σ G' :=
  ⟨fun ⟨_, hℋ⟩ ↦ ⟨_, hℋ.map_mulEquiv e⟩, fun ⟨_, hℋ'⟩ ↦ ⟨_, hℋ'.map_mulEquiv e.symm⟩⟩

/-- Group isomorphisms preserve `Group.IsSigmaFullOfSylowType`. -/
theorem isSigmaFullOfSylowType_congr {ι : Type*} {σ : ι → Set ℕ} {G G' : Type*}
    [Group G] [Group G'] (e : G ≃* G') :
    Group.IsSigmaFullOfSylowType σ G ↔ Group.IsSigmaFullOfSylowType σ G' :=
  ⟨fun hG i K' ↦ (e.symm.subgroupMap K').satisfiesPiSylow_congr.mpr (hG i (K'.map e.symm)),
    fun hG' i K ↦ (e.subgroupMap K).satisfiesPiSylow_congr.mpr (hG' i (K.map e))⟩

end MulEquiv

/-! ### 4. Permutability, $c$-permutability, $\sigma$-permutability, and finite-group helpers -/

namespace Subgroup

section PermutabilityAndCPermutability

variable {ι : Type*} {G G' : Type*} [Group G] [Group G']

/-- If $H, K \le G$ permute setwise, then $|H \sqcup K| \cdot |H \sqcap K| = |H| \cdot |K|$. -/
theorem ArePermutable.sup_card_mul_inf_card {H K : Subgroup G} (h : ArePermutable H K) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have hcard_sup : Nat.card ↥(H ⊔ K) = ((H ⊔ K : Subgroup G) : Set G).ncard :=
    (Nat.card_coe_set_eq ((H ⊔ K : Subgroup G) : Set G)).symm
  rw [hcard_sup, h.coe_sup_eq_mul]
  exact ncard_mul_mul_card_inf H K

/-- In finite $G$, $H, K \le G$ permute setwise iff $|H \sqcup K| \cdot |H \sqcap K| = |H| \cdot
|K|$. -/
theorem arePermutable_iff_sup_card_mul_inf_card [Finite G] {H K : Subgroup G} :
    ArePermutable H K ↔ Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  rw [arePermutable_iff_coe_sup_eq_mul, eq_comm, ← card_mul_card_eq_card_sup_mul_card_inf_iff,
    eq_comm]

/-- Conjugation preserves binary subgroup permutability. -/
theorem ArePermutable.conj_smul {H K : Subgroup G} (h : ArePermutable H K) (g : G) :
    ArePermutable (MulAut.conj g • H) (MulAut.conj g • K) := h.map (MulAut.conj g).toMonoidHom

/-- Two subgroups $H, K \le G$ are *conditionally permutable* (*$c$-permutable*, Guo–Shum–Skiba
2005) if $H$ permutes setwise with $K^x$ (`MulAut.conj x • K`) for some $x \in G$. -/
def AreCPermutable (H K : Subgroup G) : Prop := ∃ x : G, ArePermutable H (MulAut.conj x • K)

theorem areCPermutable_def (H K : Subgroup G) :
    AreCPermutable H K = ∃ x : G, ArePermutable H (MulAut.conj x • K) := by rfl

@[simp, grind =]
theorem areCPermutable_iff {H K : Subgroup G} :
    AreCPermutable H K ↔ ∃ x : G, ArePermutable H (MulAut.conj x • K) := Iff.rfl

/-- Any two permutable subgroups are $c$-permutable (with $x = 1$). -/
theorem AreCPermutable.of_arePermutable {H K : Subgroup G} (h : ArePermutable H K) :
    AreCPermutable H K := ⟨1, by simpa using h⟩

/-- Every subgroup is $c$-permutable with itself. -/
theorem AreCPermutable.refl (H : Subgroup G) : AreCPermutable H H :=
  AreCPermutable.of_arePermutable (ArePermutable.refl H)

/-- Conditional permutability (`Subgroup.AreCPermutable`) is symmetric. -/
theorem AreCPermutable.symm {H K : Subgroup G} (h : AreCPermutable H K) :
    AreCPermutable K H := by
  obtain ⟨x, hx⟩ := h
  have hconj := (hx.conj_smul x⁻¹).symm
  rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hconj
  exact ⟨x⁻¹, hconj⟩

/-- If $H \le K^x$ for some $x \in G$, then $H$ and $K$ are $c$-permutable. -/
theorem AreCPermutable.of_le_conj {H K : Subgroup G} {x : G} (h : H ≤ MulAut.conj x • K) :
    AreCPermutable H K := ⟨x, ArePermutable.of_le h⟩

/-- If $K^x \le H$ for some $x \in G$, then $H$ and $K$ are $c$-permutable. -/
theorem AreCPermutable.of_conj_le {H K : Subgroup G} {x : G} (h : MulAut.conj x • K ≤ H) :
    AreCPermutable H K := ⟨x, ArePermutable.of_ge h⟩

/-- Normal subgroups are $c$-permutable on the left with every subgroup. -/
theorem AreCPermutable.of_normal_left {H : Subgroup G} [H.Normal] (K : Subgroup G) :
    AreCPermutable H K := AreCPermutable.of_arePermutable (ArePermutable.of_normal_left K)

/-- Normal subgroups are $c$-permutable on the right with every subgroup. -/
theorem AreCPermutable.of_normal_right (H : Subgroup G) {K : Subgroup G} [K.Normal] :
    AreCPermutable H K := AreCPermutable.of_arePermutable (ArePermutable.of_normal_right H)

/-- Direct images along any group homomorphism preserve conditional permutability. -/
theorem AreCPermutable.map {H K : Subgroup G} (h : AreCPermutable H K) (f : G →* G') :
    AreCPermutable (H.map f) (K.map f) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨f x, (Group.conj_smul_map_hom f x K).symm ▸ hx.map f⟩

/-- Along a surjective homomorphism, preimages are $c$-permutable iff the subgroups are. -/
theorem areCPermutable_comap_iff_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    {H' K' : Subgroup G'} :
    AreCPermutable (H'.comap f) (K'.comap f) ↔ AreCPermutable H' K' := by
  refine ⟨fun h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · have hm := h.map f
    rwa [map_comap_eq_self_of_surjective hf H', map_comap_eq_self_of_surjective hf K'] at hm
  · obtain ⟨x, rfl⟩ := hf y
    have hconj_comap : MulAut.conj x • K'.comap f = (MulAut.conj (f x) • K').comap f := by
      ext g
      rw [mem_pointwise_smul_iff_inv_smul_mem, mem_comap, mem_comap,
        mem_pointwise_smul_iff_inv_smul_mem]
      change f (x⁻¹ * g * x) ∈ K' ↔ (f x)⁻¹ * f g * f x ∈ K'
      simp
    exact ⟨x, hconj_comap.symm ▸ (arePermutable_comap_iff_of_surjective hf).mpr hy⟩

/-- Group isomorphisms preserve and reflect conditional permutability. -/
@[grind =]
theorem areCPermutable_map_mulEquiv_iff (e : G ≃* G') (H K : Subgroup G) :
    AreCPermutable (H.map e.toMonoidHom) (K.map e.toMonoidHom) ↔ AreCPermutable H K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toMonoidHom⟩
  have hm := h.map e.symm.toMonoidHom
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G := by
    ext x; exact e.symm_apply_apply x
  rwa [map_map, map_map, hcomp, map_id, map_id] at hm

/-- A subgroup $S \le G$ is *$\sigma$-permutable* (Skiba 2015) if $G$ has a complete Hall
$\sigma$-set $\mathcal{H}$ such that $S$ permutes setwise with $K^x$ for all $K \in \mathcal{H}$
and $x \in G$. -/
def IsSigmaPermutable (σ : ι → Set ℕ) (S : Subgroup G) : Prop :=
  ∃ ℋ : Set (Subgroup G),
    IsCompleteHallSigmaSet σ ℋ ∧ ∀ K ∈ ℋ, ∀ x : G, ArePermutable S (MulAut.conj x • K)

theorem isSigmaPermutable_def (σ : ι → Set ℕ) (S : Subgroup G) :
    S.IsSigmaPermutable σ = (∃ ℋ : Set (Subgroup G),
      IsCompleteHallSigmaSet σ ℋ ∧ ∀ K ∈ ℋ, ∀ x : G, ArePermutable S (MulAut.conj x • K)) := by rfl

@[simp, grind =]
theorem isSigmaPermutable_iff {σ : ι → Set ℕ} {S : Subgroup G} :
    S.IsSigmaPermutable σ ↔ ∃ ℋ : Set (Subgroup G),
      IsCompleteHallSigmaSet σ ℋ ∧ ∀ K ∈ ℋ, ∀ x : G, ArePermutable S (MulAut.conj x • K) := Iff.rfl

/-- If $G$ admits a $\sigma$-permutable subgroup, then $G$ is $\sigma$-full. -/
theorem IsSigmaPermutable.isSigmaFull {σ : ι → Set ℕ} {S : Subgroup G}
    (hS : S.IsSigmaPermutable σ) : Group.IsSigmaFull σ G :=
  let ⟨ℋ, hℋ, _⟩ := hS; ⟨ℋ, hℋ⟩

/-- In a $\sigma$-full group, every globally permutable subgroup is $\sigma$-permutable. -/
theorem IsSigmaPermutable.of_isPermutable {σ : ι → Set ℕ} (hG : Group.IsSigmaFull σ G)
    (S : Subgroup G) [hS : S.IsPermutable] : S.IsSigmaPermutable σ :=
  let ⟨ℋ, hℋ⟩ := hG; ⟨ℋ, hℋ, fun K _ x ↦ hS.mul_comm_subgroup (MulAut.conj x • K)⟩

/-- In a $\sigma$-full group, every normal subgroup is $\sigma$-permutable. -/
theorem IsSigmaPermutable.of_normal {σ : ι → Set ℕ} (hG : Group.IsSigmaFull σ G)
    (N : Subgroup G) [N.Normal] : N.IsSigmaPermutable σ :=
  let ⟨ℋ, hℋ⟩ := hG; ⟨ℋ, hℋ, fun K _ x ↦ ArePermutable.of_normal_left (MulAut.conj x • K)⟩

/-- Quotient preservation of $\sigma$-permutable subgroups in finite groups. -/
theorem IsSigmaPermutable.map_quotient [Finite G] {σ : ι → Set ℕ} (hσ : Group.IsPrimePartition σ)
    {S : Subgroup G} (hS : S.IsSigmaPermutable σ) (N : Subgroup G) [N.Normal] :
    (S.map (QuotientGroup.mk' N)).IsSigmaPermutable σ := by
  let q := QuotientGroup.mk' N
  obtain ⟨ℋ, hℋ, hperm⟩ := hS
  refine ⟨{H.map q | H ∈ ℋ}, hℋ.map_quotient hσ N, ?_⟩
  rintro _ ⟨K, hK_mem, rfl⟩ xbar
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N xbar
  exact (Group.conj_smul_map_hom q x K).symm ▸ (hperm K hK_mem x).map q

/-- Group isomorphisms transport $\sigma$-permutable subgroups. -/
theorem IsSigmaPermutable.map_mulEquiv {σ : ι → Set ℕ} {S : Subgroup G}
    (hS : S.IsSigmaPermutable σ) (e : G ≃* G') :
    (S.map e.toMonoidHom).IsSigmaPermutable σ := by
  obtain ⟨ℋ, hℋ, hperm⟩ := hS
  refine ⟨map e.toMonoidHom '' ℋ, hℋ.map_mulEquiv e, ?_⟩
  rintro _ ⟨K, hK_mem, rfl⟩ y
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (Group.conj_smul_map_hom e.toMonoidHom x K).symm ▸ (hperm K hK_mem x).map e.toMonoidHom

end PermutabilityAndCPermutability

section CoprimeIndex

/-- **Coprime-index product factorization**: if $A, B \le G$ in finite $G$ have coprime indices,
then $(A : \mathrm{Set}\;G) * (B : \mathrm{Set}\;G) = \mathrm{Set.univ}$. -/
theorem mul_eq_univ_of_coprime_index {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hcop : A.index.Coprime B.index) : (A : Set G) * (B : Set G) = Set.univ := by
  have hdvd_inf : A.index * B.index ∣ (A ⊓ B).index :=
    hcop.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)
  have hinf_idx : (A ⊓ B).index = A.index * B.index :=
    le_antisymm index_inf_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (A ⊓ B).index_ne_zero_of_finite) hdvd_inf)
  have hprod : ((A : Set G) * (B : Set G)).ncard * Nat.card G = Nat.card G * Nat.card G := by
    calc ((A : Set G) * (B : Set G)).ncard * Nat.card G
        = ((A : Set G) * (B : Set G)).ncard * (Nat.card ↥(A ⊓ B) * (A ⊓ B).index) := by
            rw [(A ⊓ B).card_mul_index]
      _ = (((A : Set G) * (B : Set G)).ncard * Nat.card ↥(A ⊓ B)) * (A.index * B.index) := by
            rw [hinf_idx, mul_assoc]
      _ = (Nat.card A * Nat.card B) * (A.index * B.index) := by rw [ncard_mul_mul_card_inf A B]
      _ = (Nat.card A * A.index) * (Nat.card B * B.index) := by ac_rfl
      _ = Nat.card G * Nat.card G := by rw [A.card_mul_index, B.card_mul_index]
  have hncard : ((A : Set G) * (B : Set G)).ncard = (Set.univ : Set G).ncard := by
    rw [Set.ncard_univ]; exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hprod
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hncard.ge (Set.toFinite _)

/-- Subgroups of coprime index in a finite group permute setwise. -/
theorem arePermutable_of_coprime_index {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hcop : A.index.Coprime B.index) : ArePermutable A B := by
  rw [arePermutable_iff, mul_eq_univ_of_coprime_index hcop, mul_eq_univ_of_coprime_index hcop.symm]

end CoprimeIndex

end Subgroup

namespace Group.IsNilpotent

section NilpotentMaximalAndFrattini

variable {H : Type*} [Group H] [Finite H] [Group.IsNilpotent H]

/-- Every maximal subgroup (`IsCoatom M`) of a finite nilpotent group $H$ is normal of prime
index. -/
theorem normal_and_prime_index_of_isCoatom {M : Subgroup H} (hM : IsCoatom M) :
    M.Normal ∧ M.index.Prime := by
  have hM_norm : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  refine ⟨hM_norm, ?_⟩
  let q := QuotientGroup.mk' M
  have hidx_ne1 : M.index ≠ 1 := fun h1 ↦ hM.1 (Subgroup.index_eq_one.mp h1)
  have hcardQ : Nat.card (H ⧸ M) = M.index := M.index_eq_card.symm
  let p := (Nat.card (H ⧸ M)).minFac
  have hp : p.Prime := Nat.minFac_prime (hcardQ.symm ▸ hidx_ne1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H ⧸ M) p (Nat.minFac_dvd _)
  have hx_ne : x ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hx, h1, orderOf_one])
  have hle_comap : M ≤ (Subgroup.zpowers x).comap q := fun y hy ↦ by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
    exact Subgroup.one_mem _
  have hcomap_top : (Subgroup.zpowers x).comap q = ⊤ := by
    rcases hM.le_iff.mp hle_comap with htop | heqM
    · exact htop
    · exfalso
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M x
      have hgM : g ∈ M := heqM ▸ Subgroup.mem_zpowers (q g)
      exact hx_ne ((QuotientGroup.eq_one_iff g).mpr hgM)
  have hz_top : Subgroup.zpowers x = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)
      (Subgroup.zpowers x), hcomap_top, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M)]
  have hcard_eq : M.index = p := by
    rw [← hcardQ, ← Subgroup.card_top (G := H ⧸ M), ← hz_top, Nat.card_zpowers, hx]
  exact hcard_eq.symm ▸ hp

/-- For every prime $p \mid |H|$, a finite nilpotent group $H$ has a maximal subgroup of index
$p$. -/
theorem exists_isCoatom_index_eq {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card H) :
    ∃ M : Subgroup H, IsCoatom M ∧ M.index = p := by
  have : Fact p.Prime := ⟨hp⟩
  let Q := Subgroup.piCore ({p}ᶜ : Set ℕ) H
  have hQ_hall : Q.IsHallPiSubgroup ({p}ᶜ : Set ℕ) :=
    Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p}ᶜ : Set ℕ) H
  have hQp : IsPGroup p (H ⧸ Q) := by
    refine isPiGroup_singleton_iff_isPGroup.mp (isPiGroup_iff_prime_dvd_card.mpr fun r hr hrQ ↦ ?_)
    by_contra hr_ne
    exact hQ_hall.not_dvd_index hr (Set.mem_singleton_iff.not.mp hr_ne) (Q.index_eq_card ▸ hrQ)
  have hp_not_Q : ¬ p ∣ Nat.card Q := fun hpQ ↦
    (isPiGroup_iff_prime_dvd_card.mp hQ_hall.isPiGroup p hp hpQ) rfl
  have hp_dvd_quot : p ∣ Nat.card (H ⧸ Q) := by
    rw [← Q.index_eq_card]
    exact (hp.dvd_mul.mp (Q.card_mul_index.symm ▸ hdvd)).resolve_left hp_not_Q
  have hbot_ne_top : (⊥ : Subgroup (H ⧸ Q)) ≠ ⊤ := fun hbt ↦ by
    have h1 : Nat.card (H ⧸ Q) = 1 := by
      rw [← Subgroup.card_top (G := H ⧸ Q), ← hbt, Subgroup.card_bot]
    exact hp.not_dvd_one (h1 ▸ hp_dvd_quot)
  obtain ⟨Mbar, hMbar_coat, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup (H ⧸ Q))).resolve_left hbot_ne_top
  have hMbar_idx : Mbar.index = p := hQp.isCoatom_iff_index_eq_prime.mp hMbar_coat
  let M := Mbar.comap (QuotientGroup.mk' Q)
  have hM_idx : M.index = p :=
    (Mbar.index_comap_of_surjective (QuotientGroup.mk'_surjective Q)).trans hMbar_idx
  exact ⟨M, Subgroup.isCoatom_of_index_prime (hM_idx.symm ▸ hp), hM_idx⟩

/-- **Frattini restriction to Hall subgroups of finite nilpotent groups**: if $H$ is a finite
nilpotent group and $P \le H$ is a Hall $\pi$-subgroup of $H$, then
`(frattini H).subgroupOf P ≤ frattini P`. -/
theorem subgroupOf_frattini_le_frattini {π : Set ℕ} {P : Subgroup H}
    (hP : P.IsHallPiSubgroup π) : (frattini H).subgroupOf P ≤ frattini P := by
  have hP_eq : P = Subgroup.piCore π H :=
    Subgroup.isHallPiSubgroup_iff_eq_piCore_of_isNilpotent.mp hP
  let proj : H →* P :=
    (MulEquiv.subgroupCongr hP_eq.symm).toMonoidHom.comp <|
      (MonoidHom.fst ↥(Subgroup.piCore π H) ↥(Subgroup.piCore πᶜ H)).comp
        (Subgroup.piCoreProdComplMulEquiv π H).symm.toMonoidHom
  have hproj_id : ∀ x : P, proj (x : H) = x := fun x ↦ by
    ext
    have hmem : (x : H) ∈ Subgroup.piCore π H := hP_eq ▸ x.property
    have hsymm :=
      Subgroup.piCoreProdComplMulEquiv_symm_inl π (⟨(x : H), hmem⟩ : Subgroup.piCore π H)
    simp [proj, hsymm]
  have hfrat_le := frattini_le_comap_frattini_of_surjective (fun x : P ↦ ⟨(x : H), hproj_id x⟩)
  intro x hx
  have hx_comap : (x : H) ∈ (frattini P).comap proj := hfrat_le hx
  rwa [Subgroup.mem_comap, hproj_id x] at hx_comap

end NilpotentMaximalAndFrattini

end Group.IsNilpotent

/-! ### 5. Domain-authentic `[Nontrivial]` separation witnesses -/

section Witnesses

namespace Group

/-- Binary prime partition splitting primes into `{2}` (`false`) and odd primes (`true`). -/
def evenOddPrimePartition : Bool → Set ℕ
  | false => {2}
  | true => {p : ℕ | p.Prime ∧ p ≠ 2}

theorem evenOddPrimePartition_def (b : Bool) :
    evenOddPrimePartition b = match b with | false => {2} | true => {p : ℕ | p.Prime ∧ p ≠ 2} := by
  rfl

@[simp, grind =]
theorem evenOddPrimePartition_false : evenOddPrimePartition false = {2} := by rfl

@[simp, grind =]
theorem evenOddPrimePartition_true : evenOddPrimePartition true = {p : ℕ | p.Prime ∧ p ≠ 2} := by
  rfl

/-- `Group.evenOddPrimePartition` is a prime partition. -/
theorem isPrimePartition_evenOddPrimePartition : IsPrimePartition evenOddPrimePartition := by
  refine ⟨?_, fun p hp ↦ if hp2 : p = 2 then ⟨false, hp2⟩ else ⟨true, hp, hp2⟩, ?_⟩
  · rintro (_ | _) p hp
    · exact (Set.mem_singleton_iff.mp hp) ▸ Nat.prime_two
    · exact hp.1
  · rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · exact Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
    · exact Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
    · exact (hne rfl).elim

/-- $\mathrm{Sym}(3)$ is $\sigma$-full of Sylow type for `Group.evenOddPrimePartition`. -/
theorem isSigmaFullOfSylowType_evenOdd_perm_fin_three :
    IsSigmaFullOfSylowType evenOddPrimePartition (Equiv.Perm (Fin 3)) := by
  have : IsSolvable (Equiv.Perm (Fin 3)) := Equiv.Perm.isSolvable (by simp)
  exact IsSolvable.isSigmaFullOfSylowType evenOddPrimePartition

end Group

/-- In $\mathrm{Sym}(3)$, $A_3$ is a $\{2\}$-sylowizer of $\bot$ and $\langle (0\ 1) \rangle$ is a
$\{2, 3\}$-sylowizer of itself. -/
theorem Subgroup.isPiSylowizer_alternatingGroup_and_swap_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subgroup.IsPiSylowizer ({2} : Set ℕ) ⊥ (alternatingGroup (Fin 3)) ∧
      Subgroup.IsPiSylowizer ({2, 3} : Set ℕ)
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_, ?_⟩
  · have hA3_idx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
    have hA3_card : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      have hm := (alternatingGroup (Fin 3)).card_mul_index
      rw [hA3_idx, hcardS3] at hm; omega
    have hbot_hall : ((⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf
        (alternatingGroup (Fin 3))).IsHallPiSubgroup ({2} : Set ℕ) := by
      refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite bot_le
        (IsPiGroup.of_bot {2} _)).mpr ⟨?_, fun p _ hdvd hp2 ↦ ?_⟩
      · rw [Subgroup.relIndex_bot_left, hA3_card]; decide
      · rw [Subgroup.relIndex_bot_left, hA3_card, Set.mem_singleton_iff.mp hp2] at hdvd
        exact absurd hdvd (by decide)
    refine ⟨bot_le, hbot_hall, fun T hAT hT ↦ ?_⟩
    have hA_coat : IsCoatom (alternatingGroup (Fin 3)) :=
      Subgroup.isCoatom_of_index_prime (hA3_idx.symm ▸ Nat.prime_two)
    rcases hA_coat.le_iff.mp hAT with rfl | hTA
    · exfalso
      have htop_pi := (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite bot_le
        (IsPiGroup.of_bot {2} _)).mp hT
      exact htop_pi.2 2 Nat.prime_two
        (by rw [Subgroup.relIndex_bot_left, Subgroup.card_top, hcardS3]; decide) rfl
    · exact hTA
  · let R := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    have hR_hall2 : R.IsHallPiSubgroup ({2} : Set ℕ) :=
      Subgroup.isHallPiSubgroup_two_zpowers_swap_zero_one_fin_three
    have hR_card : Nat.card R = 2 := by
      rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
    have hR_idx : R.index = 3 := by
      have hm := R.card_mul_index; rw [hR_card, hcardS3] at hm; omega
    have hR_pi : IsPiGroup ({2, 3} : Set ℕ) R :=
      hR_hall2.isPiGroup.mono (fun _ hx ↦ by simp [Set.mem_singleton_iff.mp hx])
    have hRR : (R.subgroupOf R).IsHallPiSubgroup ({2, 3} : Set ℕ) :=
      (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_rfl hR_pi).mpr
        (by rw [Subgroup.relIndex_self]; exact Nat.IsPiNumber.one _)
    refine ⟨le_rfl, hRR, fun T hRT hT ↦ ?_⟩
    have hR_coat : IsCoatom R := Subgroup.isCoatom_of_index_prime (hR_idx.symm ▸ Nat.prime_three)
    rcases hR_coat.le_iff.mp hRT with rfl | hTR
    · exfalso
      have htop_pi := (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_top hR_pi).mp hT
      exact htop_pi.2 3 Nat.prime_three
        (by rw [Subgroup.relIndex_top_right, hR_idx]) (by simp)
    · exact hTR

/-- **Separation of $c$-permutability and permutability on $\mathrm{Sym}(3)$**:
$\langle (0\ 1) \rangle$ and $\langle (1\ 2) \rangle$ satisfy `AreCPermutable` yet fail
`ArePermutable`. -/
theorem Subgroup.areCPermutable_and_not_arePermutable_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      Subgroup.AreCPermutable
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
        (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)) ∧
      ¬ Subgroup.ArePermutable
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
        (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)) := by
  let H := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let K := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcardH : Nat.card H = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hcardK : Nat.card K = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨1, 2, by decide, rfl⟩]
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_, fun hperm ↦ ?_⟩
  · refine Subgroup.AreCPermutable.symm ⟨Equiv.swap (0 : Fin 3) 2, ?_⟩
    rw [Subgroup.conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three]
    exact Subgroup.ArePermutable.refl K
  · have hmul := hperm.sup_card_mul_inf_card
    rw [hcardH, hcardK] at hmul
    have hdvd4 : Nat.card ↥(H ⊔ K) ∣ 4 := ⟨Nat.card ↥(H ⊓ K), hmul.symm⟩
    have hdvd6 : Nat.card ↥(H ⊔ K) ∣ 6 := hcardS3 ▸ (H ⊔ K).card_subgroup_dvd_card
    have hdvd2 : Nat.card ↥(H ⊔ K) ∣ 2 := by simpa using Nat.dvd_gcd hdvd4 hdvd6
    have hle2 : Nat.card ↥(H ⊔ K) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    have hH_eq : H = H ⊔ K := Subgroup.eq_of_le_of_card_ge le_sup_left (hcardH ▸ hle2)
    have hK_eq : K = H ⊔ K := Subgroup.eq_of_le_of_card_ge le_sup_right (hcardK ▸ hle2)
    exact Subgroup.zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three (hH_eq.trans hK_eq.symm)

namespace Group

/-- Binary prime partition isolating `{3, 5}` (`false`) from all other primes (`true`). -/
def threeFivePrimePartition : Bool → Set ℕ
  | false => {3, 5}
  | true => {p : ℕ | p.Prime ∧ p ≠ 3 ∧ p ≠ 5}

theorem threeFivePrimePartition_def (b : Bool) :
    threeFivePrimePartition b =
      match b with | false => {3, 5} | true => {p : ℕ | p.Prime ∧ p ≠ 3 ∧ p ≠ 5} := by rfl

@[simp, grind =]
theorem threeFivePrimePartition_false : threeFivePrimePartition false = {3, 5} := by rfl

@[simp, grind =]
theorem threeFivePrimePartition_true :
    threeFivePrimePartition true = {p : ℕ | p.Prime ∧ p ≠ 3 ∧ p ≠ 5} := by rfl

/-- `Group.threeFivePrimePartition` is a prime partition. -/
theorem isPrimePartition_threeFivePrimePartition : IsPrimePartition threeFivePrimePartition := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (_ | _) p hp
    · exact hp.elim (fun h ↦ h ▸ Nat.prime_three) (fun h ↦ h ▸ Nat.prime_five)
    · exact hp.1
  · intro p hp
    by_cases hp3 : p = 3
    · exact ⟨false, Or.inl hp3⟩
    · exact if hp5 : p = 5 then ⟨false, Or.inr hp5⟩ else ⟨true, hp, hp3, hp5⟩
  · rintro (_ | _) (_ | _) hne
    · exact (hne rfl).elim
    · exact Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ h2.2.1 h) (fun h ↦ h2.2.2 h)
    · exact Set.disjoint_right.mpr fun _ h1 h2 ↦ h1.elim (fun h ↦ h2.2.1 h) (fun h ↦ h2.2.2 h)
    · exact (hne rfl).elim

/-- Non-solvable obstruction witness: $A_5$ fails `Group.IsSigmaFull` for
`Group.threeFivePrimePartition`. -/
theorem not_isSigmaFull_threeFive_alternatingGroup_fin_five :
    ¬ IsSigmaFull threeFivePrimePartition (alternatingGroup (Fin 5)) := by
  intro hfull
  have hmem : false ∈ sigmaIndices threeFivePrimePartition (alternatingGroup (Fin 5)) := by
    refine ⟨3, Nat.prime_three, ?_, by simp⟩
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  obtain ⟨_, hℋ⟩ := hfull
  obtain ⟨H, ⟨_, hH⟩, _⟩ := hℋ.1 false hmem
  exact not_exists_isHallPiSubgroup_three_five_alternatingGroup_fin_five ⟨H, hH⟩

end Group

end Witnesses
