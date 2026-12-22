module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.SetTheory.Cardinal.Free
public import TauCeti.GroupTheory.Amenable.FreeGroup
public import TauCeti.GroupTheory.FreeGroup.PingPong
public import TauCeti.Topology.Algebra.Group.Perm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thompson's Group $F$, Dyadic Rationals, Strong Transitivity, and Dense Free Subgroups

This module develops the dyadic rationals $\mathbb{Z}[1/2]$, the open unit dyadic interval
$D = (0, 1) \cap \mathbb{Z}[1/2]$, Richard Thompson's group $F$ on $\mathbb{R}$ and $(0, 1)$, the
Cannon–Floyd–Parry finite and infinite presentation relations, the intertwining piecewise-affine
order isomorphism $\kappa : (0, 1) \simeq_o \mathbb{R}$, strong transitivity and density in
$\mathrm{Aut}(\mathbb{Z}[1/2], \le)$ and $\mathrm{Aut}(D, \le)$ for the pointwise-convergence
topology on `Equiv.Perm`, and a finitely generated countable subgroup of
$\mathrm{Aut}(\mathbb{Z}[1/2], \le)$ that is dense for pointwise convergence while containing $F_2$
(hence non-amenable in the discrete topology).

## Main declarations

- `dyadicSubring`, `DyadicRational`, `UnitDyadicRational`
- `MulAction.IsStronglyTransitive`, `MulAction.isStronglyTransitive_iff_forall_orderEmbedding`,
  `OrderIso.toPermHom`, `OrderIso.permSubgroup`, `OrderIso.permSubgroupMulEquiv`,
  `OrderIso.isClosed_permSubgroup`,
  `OrderIso.topologicalClosure_map_toPermHom_of_isStronglyTransitive`
- `thompsonSigmaReal`, `thompsonTauReal`, `ThompsonGroupFReal`, `ThompsonGroupFReal.sigma`,
  `ThompsonGroupFReal.tau`, `ThompsonGroupFReal.gamma`, `ThompsonGroupFReal.commutator_rel_one`,
  `ThompsonGroupFReal.commutator_rel_two`, `ThompsonGroupFReal.gamma_conj_eq`,
  `ThompsonGroupFReal.gamma_conj_ne`, `ThompsonFPresented`, `ThompsonGroupFReal.presentedLift`,
  `ThompsonGroupFReal.presentedLift_surjective`
- `thompsonBreakpoint`, `thompsonKappa`, `thompsonKappaDyadic`, `thompsonSigmaUnit`,
  `thompsonTauUnit`, `ThompsonGroupFUnit`, `ThompsonGroupFUnit.mulEquivReal`
- `ThompsonGroupFReal.exists_smul_strictMono_eq`, `ThompsonGroupFReal.isStronglyTransitive_dyadic`,
  `ThompsonGroupFReal.topologicalClosure_dyadicPermSubgroup`,
  `ThompsonGroupFUnit.isStronglyTransitive_unitDyadic`,
  `ThompsonGroupFUnit.topologicalClosure_unitDyadicPermSubgroup`
- `dyadicPingPongBase`, `dyadicPingPongA`, `dyadicPingPongB`, `dyadicPingPongSetA`,
  `dyadicPingPongSetB`, `injective_lift_dyadicPingPong`, `dyadicDenseFreeSubgroup`,
  `dyadicDenseFreeSubgroup.isStronglyTransitive`,
  `dyadicDenseFreeSubgroup.topologicalClosure_map_toPermHom`,
  `dyadicDenseFreeSubgroup.freeGroupLift_injective`,
  `dyadicDenseFreeSubgroup.not_amenable_of_discrete`,
  `dyadicDenseFreeSubgroup.not_amenable_discrete`
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise commutatorElement

/-! ### 1. Dyadic rationals $\mathbb{Z}[1/2]$ and the open unit dyadic interval $D$ -/

/-- The subring $\mathbb{Z}[1/2] = \{m / 2^k \mid m \in \mathbb{Z},\, k \in \mathbb{N}\}$
of $\mathbb{R}$. -/
def dyadicSubring : Subring ℝ where
  carrier := {x : ℝ | ∃ (m : ℤ) (k : ℕ), x = (m : ℝ) / (2 : ℝ) ^ k}
  mul_mem' := by
    rintro _ _ ⟨m₁, k₁, rfl⟩ ⟨m₂, k₂, rfl⟩
    exact ⟨m₁ * m₂, k₁ + k₂, by rw [Int.cast_mul, pow_add, div_mul_div_comm]⟩
  one_mem' := ⟨1, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨m₁, k₁, rfl⟩ ⟨m₂, k₂, rfl⟩
    refine ⟨m₁ * 2 ^ k₂ + m₂ * 2 ^ k₁, k₁ + k₂, ?_⟩
    rw [div_add_div _ _ (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ two_ne_zero), pow_add]
    push_cast; ring
  zero_mem' := ⟨0, 0, by norm_num⟩
  neg_mem' := by rintro _ ⟨m, k, rfl⟩; exact ⟨-m, k, by rw [Int.cast_neg, neg_div]⟩
@[simp, grind =] theorem mem_dyadicSubring_iff {x : ℝ} :
    x ∈ dyadicSubring ↔ ∃ (m : ℤ) (k : ℕ), x = (m : ℝ) / (2 : ℝ) ^ k := Iff.rfl
theorem two_zpow_mem_dyadicSubring (n : ℤ) : (2 : ℝ) ^ n ∈ dyadicSubring := by
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn; exact ⟨(2 : ℤ) ^ n, 0, by simp⟩
  · lift -n to ℕ using (by omega) with k hk
    exact ⟨1, k, by
      rw [show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast, Int.cast_one, one_div]⟩
theorem mul_two_zpow_mem_dyadicSubring {x : ℝ} (hx : x ∈ dyadicSubring) (n : ℤ) :
    x * (2 : ℝ) ^ n ∈ dyadicSubring := dyadicSubring.mul_mem hx (two_zpow_mem_dyadicSubring n)
theorem div_two_pow_mem_dyadicSubring {x : ℝ} (hx : x ∈ dyadicSubring) (k : ℕ) :
    x / (2 : ℝ) ^ k ∈ dyadicSubring := by
  simpa [div_eq_mul_inv, zpow_neg, zpow_natCast]
    using mul_two_zpow_mem_dyadicSubring hx (-(k : ℤ))
theorem one_div_three_notMem_dyadicSubring : (1 / 3 : ℝ) ∉ dyadicSubring := by
  rintro ⟨m, k, h⟩
  have h1 := (div_eq_div_iff (by norm_num : (3 : ℝ) ≠ 0) (pow_ne_zero k two_ne_zero)).mp h
  have heqZ : (2 : ℤ) ^ k = 3 * m := Int.cast_injective (show (((2 : ℤ) ^ k : ℤ) : ℝ) =
    ((3 * m : ℤ) : ℝ) by push_cast; linarith)
  lift m to ℕ using (by have := pow_nonneg (by decide : (0 : ℤ) ≤ 2) k; omega)
  have hdvd : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow ⟨m, by exact_mod_cast heqZ⟩
  omega
theorem dyadicSubring_eq_closure : dyadicSubring = Subring.closure {(2⁻¹ : ℝ)} := by
  refine le_antisymm ?_
    (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨1, 1, by norm_num⟩))
  rintro _ ⟨m, k, rfl⟩; rw [div_eq_mul_inv, ← inv_pow]
  exact Subring.mul_mem _ (intCast_mem _ m)
    (Subring.pow_mem _ (Subring.subset_closure (Set.mem_singleton _)) k)
theorem exists_dyadicSubring_btwn {a b : ℝ} (hab : a < b) :
    ∃ d ∈ dyadicSubring, a < d ∧ d < b := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hab) (by norm_num : (1 / 2 : ℝ) < 1)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hgap : 1 < (b - a) * (2 : ℝ) ^ k := by
    have hk' := mul_lt_mul_of_pos_left hk h2k; rw [← mul_pow] at hk'; norm_num at hk'; linarith
  let m : ℤ := ⌊a * (2 : ℝ) ^ k⌋ + 1
  exact ⟨(m : ℝ) / (2 : ℝ) ^ k, ⟨m, k, rfl⟩,
    (lt_div_iff₀ h2k).mpr (by push_cast [m]; exact Int.lt_floor_add_one _),
    (div_lt_iff₀ h2k).mpr (by push_cast [m]; linarith [Int.floor_le (a * (2 : ℝ) ^ k)])⟩
theorem dense_dyadicSubring : Dense (dyadicSubring : Set ℝ) := by
  rw [Metric.dense_iff]; intro x r hr
  obtain ⟨d, hd, h1, h2⟩ := exists_dyadicSubring_btwn (show x - r / 2 < x + r / 2 by linarith)
  exact ⟨d, Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), hd⟩
theorem OrderIso.eq_of_eqOn_dyadicSubring {f g : ℝ ≃o ℝ}
    (h : ∀ x ∈ dyadicSubring, f x = g x) : f = g := by
  ext x; by_contra hne; rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · obtain ⟨d, hd, hxd, hdf⟩ := exists_dyadicSubring_btwn (f.lt_symm_apply.mpr hlt)
    linarith [g.strictMono hxd, f.lt_symm_apply.mp hdf, h d hd]
  · exact hne heq
  · obtain ⟨d, hd, hxd, hdg⟩ := exists_dyadicSubring_btwn (g.lt_symm_apply.mpr hgt)
    linarith [f.strictMono hxd, g.lt_symm_apply.mp hdg, h d hd]

/-- Carrier type for $\mathbb{Z}[1/2] \subseteq \mathbb{R}$, inheriting the subring and order
structures from `dyadicSubring` and equipped with the discrete topology. -/
abbrev DyadicRational : Type := dyadicSubring

namespace DyadicRational
instance instCountable : Countable DyadicRational :=
  Function.Surjective.countable (f := fun p : ℤ × ℕ ↦
    (⟨(p.1 : ℝ) / (2 : ℝ) ^ p.2, ⟨p.1, p.2, rfl⟩⟩ : DyadicRational))
    fun ⟨_, ⟨m, k, rfl⟩⟩ ↦ ⟨(m, k), rfl⟩
instance instDenselyOrdered : DenselyOrdered DyadicRational :=
  ⟨fun _ _ hxy ↦
    let ⟨d, hd, h1, h2⟩ := exists_dyadicSubring_btwn hxy; ⟨⟨d, hd⟩, h1, h2⟩⟩
instance instNoMinOrder : NoMinOrder DyadicRational :=
  ⟨fun x ↦ ⟨x - 1, show (x : ℝ) - 1 < x by linarith⟩⟩
instance instNoMaxOrder : NoMaxOrder DyadicRational :=
  ⟨fun x ↦ ⟨x + 1, show (x : ℝ) < (x : ℝ) + 1 by linarith⟩⟩
instance instTopologicalSpace : TopologicalSpace DyadicRational := ⊥
instance instDiscreteTopology : DiscreteTopology DyadicRational := ⟨rfl⟩
end DyadicRational

/-- Carrier type for $D = (0, 1) \cap \mathbb{Z}[1/2]$ with linear order and discrete topology. -/
@[ext] structure UnitDyadicRational where
  /-- The underlying real number of a dyadic rational in `(0, 1)`. -/
  val : ℝ
  mem_Ioo : val ∈ Set.Ioo (0 : ℝ) 1
  mem_dyadic : val ∈ dyadicSubring

namespace UnitDyadicRational
instance instCoeOutReal : CoeOut UnitDyadicRational ℝ := ⟨val⟩
theorem val_injective : Function.Injective val := fun _ _ ↦ UnitDyadicRational.ext
/-- The canonical element `1 / 2` in `UnitDyadicRational`. -/
noncomputable def half : UnitDyadicRational :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ⟨1, 1, by norm_num⟩⟩
@[simp, grind =] theorem val_half : half.val = 1 / 2 := rfl
noncomputable instance instInhabited : Inhabited UnitDyadicRational := ⟨half⟩
instance instNontrivial : Nontrivial UnitDyadicRational :=
  ⟨⟨half, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ⟨1, 2, by norm_num⟩⟩,
    fun h ↦ by have hv := congrArg val h; norm_num [half] at hv⟩⟩
noncomputable instance instLinearOrder : LinearOrder UnitDyadicRational :=
  LinearOrder.lift' val val_injective
@[simp, grind =] theorem le_iff_val_le {x y : UnitDyadicRational} :
    x ≤ y ↔ x.val ≤ y.val := Iff.rfl
@[simp, grind =] theorem lt_iff_val_lt {x y : UnitDyadicRational} :
    x < y ↔ x.val < y.val := Iff.rfl
instance instDenselyOrdered : DenselyOrdered UnitDyadicRational where
  dense x y hxy :=
    let ⟨d, hd, h1, h2⟩ := exists_dyadicSubring_btwn hxy
    ⟨⟨d, ⟨lt_trans x.mem_Ioo.1 h1, lt_trans h2 y.mem_Ioo.2⟩, hd⟩, h1, h2⟩
instance instNoMinOrder : NoMinOrder UnitDyadicRational where
  exists_lt x := ⟨⟨x.val / 2, ⟨by linarith [x.mem_Ioo.1], by linarith [x.mem_Ioo.2]⟩,
    by simpa using div_two_pow_mem_dyadicSubring x.mem_dyadic 1⟩,
    show x.val / 2 < x.val by linarith [x.mem_Ioo.1]⟩
instance instNoMaxOrder : NoMaxOrder UnitDyadicRational where
  exists_gt x := by
    refine ⟨⟨(x.val + 1) / 2, ⟨by linarith [x.mem_Ioo.1], by linarith [x.mem_Ioo.2]⟩, ?_⟩,
      show x.val < (x.val + 1) / 2 by linarith [x.mem_Ioo.2]⟩
    simpa using div_two_pow_mem_dyadicSubring
      (dyadicSubring.add_mem x.mem_dyadic dyadicSubring.one_mem) 1
/-- Coercion from `UnitDyadicRational` to `DyadicRational`. -/
def toDyadic (x : UnitDyadicRational) : DyadicRational := ⟨x.val, x.mem_dyadic⟩
@[simp, grind =] theorem val_toDyadic (x : UnitDyadicRational) : (toDyadic x : ℝ) = x.val := rfl
/-- Coercion from `UnitDyadicRational` to the open unit interval `Set.Ioo (0 : ℝ) 1`. -/
def toIoo (x : UnitDyadicRational) : Set.Ioo (0 : ℝ) 1 := ⟨x.val, x.mem_Ioo⟩
@[simp, grind =] theorem coe_toIoo (x : UnitDyadicRational) : (toIoo x : ℝ) = x.val := rfl
instance instCountable : Countable UnitDyadicRational :=
  Function.Injective.countable (f := toDyadic) fun _ _ h ↦ val_injective (congrArg Subtype.val h)
instance instTopologicalSpace : TopologicalSpace UnitDyadicRational := ⊥
instance instDiscreteTopology : DiscreteTopology UnitDyadicRational := ⟨rfl⟩
end UnitDyadicRational

/-! ### 2. Strong transitivity and pointwise density in $\mathrm{Aut}(X, \le)$ -/

namespace MulAction
/-- $G$ acts *strongly transitively* on $\alpha$ if it acts pretransitively on
`Set.powersetCard α n` for every $n \in \mathbb{N}$. -/
def IsStronglyTransitive (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] : Prop :=
  ∀ n : ℕ, IsPretransitive G (Set.powersetCard α n)
theorem isStronglyTransitive_def (G α : Type*) [Group G] [MulAction G α] [DecidableEq α] :
    IsStronglyTransitive G α = ∀ n : ℕ, IsPretransitive G (Set.powersetCard α n) := rfl
@[simp, grind =] theorem isStronglyTransitive_iff {G α : Type*} [Group G] [MulAction G α]
    [DecidableEq α] : IsStronglyTransitive G α ↔
      ∀ (n : ℕ) (A B : Set.powersetCard α n), ∃ g : G, g • A = B := by
  simp [IsStronglyTransitive, isPretransitive_iff]
theorem isStronglyTransitive_perm (α : Type*) [DecidableEq α] :
    IsStronglyTransitive (Equiv.Perm α) α := fun _ ↦ Set.powersetCard.isPretransitive
theorem not_isStronglyTransitive_multiplicative_int :
    ¬ IsStronglyTransitive (Multiplicative ℤ) ℤ := by
  intro h
  obtain ⟨g, hg⟩ := isStronglyTransitive_iff.mp h 2 ⟨{0, 1}, by simp [Set.powersetCard]⟩
    ⟨{0, 2}, by simp [Set.powersetCard]⟩
  have hg' : g • ({0, 1} : Finset ℤ) = ({0, 2} : Finset ℤ) := congrArg Subtype.val hg
  have h0 : g.toAdd + 0 ∈ ({0, 2} : Finset ℤ) := hg' ▸ Finset.smul_mem_smul_finset (by simp)
  have h1 : g.toAdd + 1 ∈ ({0, 2} : Finset ℤ) := hg' ▸ Finset.smul_mem_smul_finset (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1; omega
theorem isStronglyTransitive_iff_forall_orderEmbedding {G α : Type*} [Group G] [LinearOrder α]
    [DecidableEq α] [MulAction G α] (hmono : ∀ g : G, Monotone (g • · : α → α)) :
    IsStronglyTransitive G α ↔
      ∀ (n : ℕ) (x y : Fin n ↪o α), ∃ g : G, ∀ i : Fin n, g • x i = y i := by
  have hstrict : ∀ g : G, StrictMono (g • · : α → α) := fun g a b hab ↦
    lt_of_le_of_ne (hmono g hab.le) fun heq ↦ hab.ne (MulAction.injective g heq)
  rw [isStronglyTransitive_iff]; constructor
  · intro h n x y
    obtain ⟨g, hg⟩ := h n (Set.powersetCard.ofFinEmbEquiv x) (Set.powersetCard.ofFinEmbEquiv y)
    refine ⟨g, fun i ↦ ?_⟩
    let gx : Fin n ↪o α := OrderEmbedding.ofStrictMono (fun j ↦ g • x j)
      ((hstrict g).comp x.strictMono)
    have hrange : (Set.powersetCard.ofFinEmbEquiv gx : Finset α) =
        (Set.powersetCard.ofFinEmbEquiv y : Finset α) := by
      rw [← hg, Set.powersetCard.coe_smul]; ext z
      simp only [Set.powersetCard.ofFinEmbEquiv_apply, Set.powersetCard.val_ofFinEmb,
        Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_smul_finset]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨x j, ⟨j, rfl⟩, hj⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
    exact DFunLike.congr_fun (Set.powersetCard.ofFinEmbEquiv.injective (Subtype.ext hrange)) i
  · intro h n A B
    obtain ⟨g, hg⟩ := h n (Set.powersetCard.ofFinEmbEquiv.symm A)
      (Set.powersetCard.ofFinEmbEquiv.symm B)
    refine ⟨g, Subtype.ext ?_⟩; rw [Set.powersetCard.coe_smul]; ext z
    simp only [Finset.mem_smul_finset]; constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem A a).mpr ha with ⟨i, rfl⟩
      exact hg i ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem B _).mp ⟨i, rfl⟩
    · intro hz
      rcases (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem B z).mpr hz with ⟨i, rfl⟩
      exact ⟨Set.powersetCard.ofFinEmbEquiv.symm A i,
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem A _).mp ⟨i, rfl⟩, hg i⟩
end MulAction

namespace OrderIso
/-- Canonical injective homomorphism embedding $\alpha \simeq_o \alpha$ into `Equiv.Perm α`. -/
def toPermHom {α : Type*} [Preorder α] : (α ≃o α) →* Equiv.Perm α :=
  ⟨⟨fun e ↦ e.toEquiv, rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem toPermHom_apply {α : Type*} [Preorder α] (e : α ≃o α) :
    toPermHom e = e.toEquiv := rfl
@[simp, grind =] theorem toPermHom_apply_apply {α : Type*} [Preorder α] (e : α ≃o α)
    (x : α) : toPermHom e x = e x := rfl
theorem toPermHom_injective {α : Type*} [Preorder α] :
    Function.Injective (toPermHom (α := α)) :=
  fun _ _ h ↦ RelIso.ext fun x ↦ DFunLike.congr_fun h x

/-- The subgroup of `Equiv.Perm α` consisting of all order automorphisms of $\alpha$. -/
def permSubgroup (α : Type*) [Preorder α] : Subgroup (Equiv.Perm α) :=
  (toPermHom (α := α)).range
@[simp, grind =] theorem mem_permSubgroup_iff {α : Type*} [Preorder α] {σ : Equiv.Perm α} :
    σ ∈ permSubgroup α ↔ ∀ x y : α, x ≤ y ↔ σ x ≤ σ y :=
  ⟨fun ⟨e, he⟩ _ _ ↦ he ▸ e.map_rel_iff.symm,
    fun h ↦ ⟨⟨σ, fun {x y} ↦ (h x y).symm⟩, rfl⟩⟩
theorem swap_zero_one_notMem_permSubgroup_int : Equiv.swap (0 : ℤ) 1 ∉ permSubgroup ℤ := by
  rw [mem_permSubgroup_iff]; intro h; have h01 := (h 0 1).mp (by decide); simp at h01
/-- Canonical isomorphism between `α ≃o α` and its image `OrderIso.permSubgroup α`. -/
def permSubgroupMulEquiv (α : Type*) [Preorder α] : (α ≃o α) ≃* permSubgroup α where
  toFun e := ⟨toPermHom e, e, rfl⟩
  invFun σ := ⟨σ.val, fun {x y} ↦ ((mem_permSubgroup_iff.mp σ.property) x y).symm⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
@[simp, grind =] theorem coe_permSubgroupMulEquiv_apply {α : Type*} [Preorder α]
    (e : α ≃o α) : (permSubgroupMulEquiv α e : Equiv.Perm α) = toPermHom e := rfl
theorem isClosed_permSubgroup (α : Type*) [Preorder α] [TopologicalSpace α]
    [DiscreteTopology α] : IsClosed (permSubgroup α : Set (Equiv.Perm α)) := by
  have heq : (permSubgroup α : Set (Equiv.Perm α)) = ⋂ (x : α) (y : α),
      (fun σ : Equiv.Perm α ↦ (σ x, σ y)) ⁻¹' {p | x ≤ y ↔ p.1 ≤ p.2} := by
    ext σ; simp [mem_permSubgroup_iff]
  rw [heq]; exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ (isClosed_discrete _).preimage
    ((Equiv.Perm.continuous_apply x).prodMk (Equiv.Perm.continuous_apply y))
theorem topologicalClosure_map_toPermHom_of_isStronglyTransitive {α : Type*} [LinearOrder α]
    [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] {H : Subgroup (α ≃o α)}
    (hH : MulAction.IsStronglyTransitive H α) :
    (H.map toPermHom).topologicalClosure = permSubgroup α := by
  refine le_antisymm (Subgroup.topologicalClosure_minimal _
    (by rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩) (isClosed_permSubgroup α)) ?_
  rintro σ ⟨f, rfl⟩
  change toPermHom f ∈ closure ((H.map toPermHom : Subgroup _) : Set (Equiv.Perm α))
  rw [mem_closure_iff_nhds]; intro U hU
  have hcont : Continuous (fun τ : Equiv.Perm α ↦ toPermHom f * τ) :=
    continuous_const.mul continuous_id
  have hpre : (toPermHom f * ·) ⁻¹' U ∈ 𝓝 (1 : Equiv.Perm α) := by
    simpa using hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨s, hs, hsU⟩ := Equiv.Perm.hasBasis_nhds_one_fixingSubgroup.mem_iff.mp hpre
  let A : Finset α := hs.toFinset; let x : Fin A.card ↪o α := A.orderEmbOfFin rfl
  obtain ⟨⟨h, hh⟩, hxy⟩ := (MulAction.isStronglyTransitive_iff_forall_orderEmbedding
    (G := H) (fun g ↦ g.val.monotone)).mp hH A.card x (x.trans f.toOrderEmbedding)
  have hτ : (toPermHom f)⁻¹ * toPermHom h ∈ fixingSubgroup (Equiv.Perm α) s := by
    rw [mem_fixingSubgroup_iff]; intro a ha; change f.symm (h a) = a
    have ha' : a ∈ Set.range x := by rw [Finset.range_orderEmbOfFin]; exact hs.mem_toFinset.mpr ha
    rcases ha' with ⟨i, rfl⟩; rw [show h (x i) = f (x i) from hxy i, f.symm_apply_apply]
  exact ⟨toPermHom h, (mul_inv_cancel_left (toPermHom f) (toPermHom h)) ▸ hsU hτ, h, hh, rfl⟩

/-- Inclusion of a subgroup `H ≤ (α ≃o α)` into `OrderIso.permSubgroup α`. -/
def subgroupToPermSubgroupHom {α : Type*} [Preorder α] (H : Subgroup (α ≃o α)) :
    H →* permSubgroup α :=
  ⟨⟨fun h ↦ permSubgroupMulEquiv α h.val, by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
theorem denseRange_subgroupToPermSubgroupHom_of_isStronglyTransitive {α : Type*} [LinearOrder α]
    [DecidableEq α] [TopologicalSpace α] [DiscreteTopology α] {H : Subgroup (α ≃o α)}
    (hH : MulAction.IsStronglyTransitive H α) : DenseRange (subgroupToPermSubgroupHom H) := by
  intro σ; rw [mem_closure_iff_nhds]; intro V hV
  rw [nhds_induced, Filter.mem_comap] at hV; rcases hV with ⟨U, hU, hUV⟩
  have hcl : σ.val ∈ closure ((H.map toPermHom : Subgroup _) : Set (Equiv.Perm α)) :=
    (topologicalClosure_map_toPermHom_of_isStronglyTransitive hH).ge σ.property
  rcases mem_closure_iff_nhds.mp hcl U hU with ⟨_, hmemU, h, hh, rfl⟩
  exact ⟨⟨toPermHom h, h, rfl⟩, hUV hmemU, ⟨h, hh⟩, rfl⟩
end OrderIso

/-! ### 3. Real-line realization of Thompson's group $F$ and presentation relations -/

/-- The shift generator $\sigma(x) = x - 1$ of Thompson's group $F$ on $\mathbb{R}$. -/
noncomputable def thompsonSigmaReal : ℝ ≃o ℝ :=
  ⟨⟨(· - 1), (· + 1), fun _ ↦ by ring, fun _ ↦ by ring⟩, by intro a b; simp⟩
@[simp, grind =] theorem thompsonSigmaReal_apply (x : ℝ) : thompsonSigmaReal x = x - 1 := rfl
@[simp, grind =] theorem thompsonSigmaReal_symm_apply (x : ℝ) :
    thompsonSigmaReal.symm x = x + 1 := rfl
@[simp, grind =] theorem thompsonSigmaReal_zpow_apply (n : ℤ) (x : ℝ) :
    (thompsonSigmaReal ^ n) x = x - n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, RelIso.mul_apply, ih, thompsonSigmaReal_apply]
    push_cast; ring
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, RelIso.mul_apply, ih]
    change thompsonSigmaReal.symm _ = _; rw [thompsonSigmaReal_symm_apply]; push_cast; ring

/-- The piecewise-affine generator $\tau$ of Thompson's group $F$ on $\mathbb{R}$. -/
noncomputable def thompsonTauReal : ℝ ≃o ℝ where
  toFun x := if x ≤ 0 then x else if x ≤ 2 then x / 2 else x - 1
  invFun x := if x ≤ 0 then x else if x ≤ 1 then 2 * x else x + 1
  left_inv x := by dsimp only; split_ifs <;> linarith
  right_inv x := by dsimp only; split_ifs <;> linarith
  map_rel_iff' := by
    intro a b; change (if a ≤ 0 then a else if a ≤ 2 then a / 2 else a - 1) ≤
      (if b ≤ 0 then b else if b ≤ 2 then b / 2 else b - 1) ↔ a ≤ b
    split_ifs <;> constructor <;> intro h <;> linarith
theorem thompsonTauReal_apply (x : ℝ) :
    thompsonTauReal x = if x ≤ 0 then x else if x ≤ 2 then x / 2 else x - 1 := rfl
theorem thompsonTauReal_symm_apply (x : ℝ) :
    thompsonTauReal.symm x = if x ≤ 0 then x else if x ≤ 1 then 2 * x else x + 1 := rfl
@[simp] theorem thompsonTauReal_of_nonpos {x : ℝ} (hx : x ≤ 0) : thompsonTauReal x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h
@[simp] theorem thompsonTauReal_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    thompsonTauReal x = x / 2 := by rw [thompsonTauReal_apply]; split_ifs <;> linarith
@[simp] theorem thompsonTauReal_of_two_le {x : ℝ} (hx : 2 ≤ x) : thompsonTauReal x = x - 1 := by
  rw [thompsonTauReal_apply]; split_ifs <;> linarith

/-- Real-line realization $F_{\mathbb{R}} = \langle \sigma, \tau \rangle \le
(\mathbb{R} \simeq_o \mathbb{R})$. -/
noncomputable def ThompsonGroupFReal : Subgroup (ℝ ≃o ℝ) :=
  Subgroup.closure {thompsonSigmaReal, thompsonTauReal}
theorem countable_of_surjective_freeGroup {G α : Type*} [Group G] [Countable α]
    (f : α → G) (hgen : Subgroup.closure (Set.range f) = ⊤) : Countable G :=
  Function.Surjective.countable (f := FreeGroup.lift f) fun g ↦
    Subgroup.closure_induction (p := fun x _ ↦ x ∈ Set.range (FreeGroup.lift f))
      (by rintro _ ⟨i, rfl⟩; exact ⟨FreeGroup.of i, by simp⟩) ⟨1, map_one _⟩
      (by rintro _ _ _ _ ⟨wx, rfl⟩ ⟨wy, rfl⟩; exact ⟨wx * wy, map_mul _ _ _⟩)
      (by rintro _ _ ⟨wx, rfl⟩; exact ⟨wx⁻¹, map_inv _ _⟩)
      (hgen.symm ▸ Subgroup.mem_top g)
theorem Subgroup.closure_eq_top_of_subtype_image {G : Type*} [Group G] {H : Subgroup G}
    {S : Set H} {T : Set G} (hH : H = Subgroup.closure T) (hS : H.subtype '' S = T) :
    Subgroup.closure S = ⊤ := by
  ext ⟨g, hg⟩; simp only [Subgroup.mem_top, iff_true]
  have hcl : g ∈ (Subgroup.closure S).map H.subtype := by
    rw [MonoidHom.map_closure, hS]; exact hH ▸ hg
  rcases hcl with ⟨k, hk, hkg⟩; exact (Subtype.ext hkg : k = ⟨g, hg⟩) ▸ hk

namespace ThompsonGroupFReal

/-- The translation generator `x ↦ x + 1` of `ThompsonGroupFReal`. -/
noncomputable def sigma : ThompsonGroupFReal :=
  ⟨thompsonSigmaReal, Subgroup.subset_closure (by simp)⟩
/-- The piecewise-linear generator `τ` of `ThompsonGroupFReal`. -/
noncomputable def tau : ThompsonGroupFReal :=
  ⟨thompsonTauReal, Subgroup.subset_closure (by simp)⟩
@[simp, grind =] theorem coe_sigma : (sigma : ℝ ≃o ℝ) = thompsonSigmaReal := rfl
@[simp, grind =] theorem coe_tau : (tau : ℝ ≃o ℝ) = thompsonTauReal := rfl
theorem closure_sigma_tau_eq_top :
    Subgroup.closure ({sigma, tau} : Set ThompsonGroupFReal) = ⊤ :=
  Subgroup.closure_eq_top_of_subtype_image rfl (by ext; simp [sigma, tau])
instance instFG : Group.FG ThompsonGroupFReal :=
  Group.fg_iff.mpr ⟨{sigma, tau}, closure_sigma_tau_eq_top, by simp⟩
instance instCountable : Countable ThompsonGroupFReal :=
  countable_of_surjective_freeGroup (α := Fin 2) ![sigma, tau]
    (by rw [show Set.range (![sigma, tau] : Fin 2 → _) = {sigma, tau} by ext; simp; tauto,
      closure_sigma_tau_eq_top])
theorem commute_sigma_tau_inv_of_fix_le_one {v : ThompsonGroupFReal}
    (hv_le : ∀ x : ℝ, x ≤ 1 → (v : ℝ ≃o ℝ) x = x)
    (hv_ge : ∀ x : ℝ, 1 ≤ x → 1 ≤ (v : ℝ ≃o ℝ) x) :
    ⁅sigma * tau⁻¹, v⁆ = 1 := by
  rw [commutatorElement_def, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]; apply Subtype.ext; ext x
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_sigma, coe_tau, RelIso.mul_apply]
  change thompsonSigmaReal (thompsonTauReal.symm ((v : ℝ ≃o ℝ) x)) =
    (v : ℝ ≃o ℝ) (thompsonSigmaReal (thompsonTauReal.symm x))
  have hu_ge : ∀ y : ℝ, 1 ≤ y → thompsonSigmaReal (thompsonTauReal.symm y) = y := by
    intro y hy; rw [thompsonSigmaReal_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith
  have hu_le : ∀ y : ℝ, y ≤ 1 → thompsonSigmaReal (thompsonTauReal.symm y) ≤ 1 := by
    intro y hy; rw [thompsonSigmaReal_apply, thompsonTauReal_symm_apply]; split_ifs <;> linarith
  by_cases hx : x ≤ 1
  · rw [hv_le x hx, hv_le _ (hu_le x hx)]
  · push Not at hx; rw [hu_ge x hx.le, hu_ge _ (hv_ge x hx.le)]
theorem commutator_rel_one : ⁅sigma * tau⁻¹, sigma⁻¹ * tau * sigma⁆ = 1 := by
  refine commute_sigma_tau_inv_of_fix_le_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_sigma, coe_tau, RelIso.mul_apply]
    change thompsonSigmaReal.symm (thompsonTauReal (x - 1)) = x
    rw [thompsonTauReal_of_nonpos (by linarith), thompsonSigmaReal_symm_apply]; ring
  · simp only [Subgroup.coe_mul, InvMemClass.coe_inv, coe_sigma, coe_tau, RelIso.mul_apply]
    change 1 ≤ thompsonSigmaReal.symm (thompsonTauReal (x - 1))
    rw [thompsonSigmaReal_symm_apply, thompsonTauReal_apply]; split_ifs <;> linarith
theorem commutator_rel_two :
    ⁅sigma * tau⁻¹, sigma ^ (-2 : ℤ) * tau * sigma ^ (2 : ℤ)⁆ = 1 := by
  refine commute_sigma_tau_inv_of_fix_le_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma, coe_tau, RelIso.mul_apply,
      thompsonSigmaReal_zpow_apply]
    rw [thompsonTauReal_of_nonpos (by push_cast; linarith)]; push_cast; ring
  · simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma, coe_tau, RelIso.mul_apply,
      thompsonSigmaReal_zpow_apply]
    rw [thompsonTauReal_apply]; push_cast; split_ifs <;> linarith

/-- Cannon–Floyd–Parry generators $\gamma_0 = \sigma$ and
$\gamma_n = \sigma^{1-n}\tau\sigma^{n-1}$ ($n \ge 1$). -/
noncomputable def gamma : ℕ → ThompsonGroupFReal
  | 0 => sigma
  | n + 1 => sigma ^ (1 - ((n + 1 : ℕ) : ℤ)) * tau * sigma ^ (((n + 1 : ℕ) : ℤ) - 1)
@[simp, grind =] theorem gamma_zero : gamma 0 = sigma := rfl
theorem gamma_of_pos {n : ℕ} (hn : 0 < n) :
    gamma n = sigma ^ (1 - (n : ℤ)) * tau * sigma ^ ((n : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; rfl
theorem gamma_apply_of_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gamma n : ℝ ≃o ℝ) x = thompsonTauReal (x - ((n : ℝ) - 1)) + ((n : ℝ) - 1) := by
  rw [gamma_of_pos hn]
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma, coe_tau, RelIso.mul_apply,
    thompsonSigmaReal_zpow_apply]; push_cast; ring_nf
theorem gamma_inv_apply_of_pos {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (gamma n : ℝ ≃o ℝ)⁻¹ x =
      thompsonTauReal.symm (x - ((n : ℝ) - 1)) + ((n : ℝ) - 1) := by
  have hinv : (gamma n)⁻¹ = sigma ^ (1 - (n : ℤ)) * tau⁻¹ * sigma ^ ((n : ℤ) - 1) := by
    rw [gamma_of_pos hn, mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, neg_sub, neg_sub,
      mul_assoc]
  have happ := DFunLike.congr_fun (congrArg Subtype.val hinv) x
  simp only [Subgroup.coe_mul, Subgroup.coe_zpow, InvMemClass.coe_inv, coe_sigma, coe_tau,
    RelIso.mul_apply, thompsonSigmaReal_zpow_apply] at happ
  rw [happ]; change thompsonTauReal.symm _ - _ = _; push_cast; ring_nf

/-- **Cannon–Floyd–Parry shift conjugation**: $\gamma_m^{-1} \gamma_n \gamma_m = \gamma_{n+1}$
for all $m < n$. -/
theorem gamma_conj_eq {m n : ℕ} (hmn : m < n) :
    (gamma m)⁻¹ * gamma n * gamma m = gamma (n + 1) := by
  have hn : 0 < n := Nat.zero_lt_of_lt hmn
  cases m with
  | zero =>
    rw [gamma_zero, gamma_of_pos hn, gamma_of_pos (Nat.succ_pos n),
      show (1 : ℤ) - ((n + 1 : ℕ) : ℤ) = (-1 : ℤ) + (1 - (n : ℤ)) by push_cast; omega,
      show (((n + 1 : ℕ) : ℤ) - 1) = ((n : ℤ) - 1) + 1 by push_cast; omega,
      zpow_add, zpow_add, zpow_neg_one, zpow_one]; group
  | succ k =>
    have hm : 0 < k + 1 := Nat.succ_pos k
    have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    apply Subtype.ext; ext x; simp only [Subgroup.coe_mul, InvMemClass.coe_inv, RelIso.mul_apply]
    by_cases hxn : x ≤ n
    · have hgm : (gamma (k + 1) : ℝ ≃o ℝ) x ≤ (n : ℝ) - 1 := by
        rw [gamma_apply_of_pos hm, thompsonTauReal_apply]
        push_cast at hle ⊢; split_ifs <;> linarith
      have hgn : (gamma n : ℝ ≃o ℝ) ((gamma (k + 1) : ℝ ≃o ℝ) x) =
          (gamma (k + 1) : ℝ ≃o ℝ) x := by
        rw [gamma_apply_of_pos hn, thompsonTauReal_of_nonpos (by linarith)]; ring
      rw [hgn, gamma_apply_of_pos (Nat.succ_pos n)]
      change (gamma (k + 1) : ℝ ≃o ℝ).symm ((gamma (k + 1) : ℝ ≃o ℝ) x) = _
      rw [OrderIso.symm_apply_apply, thompsonTauReal_of_nonpos (by push_cast; linarith)]
      push_cast; ring
    · push Not at hxn
      have hgm : (gamma (k + 1) : ℝ ≃o ℝ) x = x - 1 := by
        rw [gamma_apply_of_pos hm, thompsonTauReal_of_two_le (by push_cast at hle ⊢; linarith)]
        ring
      have hgn_gt : ((k + 1 : ℕ) : ℝ) < (gamma n : ℝ ≃o ℝ) (x - 1) := by
        rw [gamma_apply_of_pos hn, thompsonTauReal_apply]
        push_cast at hle ⊢; split_ifs <;> linarith
      rw [hgm, gamma_inv_apply_of_pos hm, thompsonTauReal_symm_apply]
      split_ifs <;> [linarith; linarith;
        (rw [gamma_apply_of_pos hn, gamma_apply_of_pos (Nat.succ_pos n)]; push_cast; ring_nf)]

/-- **Sharp non-commutation**: $\gamma_m^{-1} \gamma_n \gamma_m \ne \gamma_n$ for all $m < n$. -/
theorem gamma_conj_ne {m n : ℕ} (hmn : m < n) :
    (gamma m)⁻¹ * gamma n * gamma m ≠ gamma n := by
  rw [gamma_conj_eq hmn]; intro heq
  have heval := DFunLike.congr_fun (congrArg Subtype.val heq) (n : ℝ)
  rw [gamma_apply_of_pos (Nat.succ_pos n), gamma_apply_of_pos (Nat.zero_lt_of_lt hmn)] at heval
  push_cast at heval
  rw [show (n : ℝ) - ((n : ℝ) + 1 - 1) = 0 by ring,
    show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, thompsonTauReal_of_nonpos le_rfl,
    thompsonTauReal_of_mem_Icc zero_le_one (by norm_num)] at heval
  linarith

end ThompsonGroupFReal

/-- First finite-presentation relator `[σ τ⁻¹, σ⁻¹ τ σ]` of Thompson's group `F`. -/
def thompsonRelatorOne : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹,
    (FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of (1 : Fin 2) * FreeGroup.of (0 : Fin 2)⁆
/-- Second finite-presentation relator `[σ τ⁻¹, σ⁻² τ σ²]` of Thompson's group `F`. -/
def thompsonRelatorTwo : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2) * (FreeGroup.of (1 : Fin 2))⁻¹,
    (FreeGroup.of (0 : Fin 2)) ^ (-2 : ℤ) * FreeGroup.of (1 : Fin 2) *
      (FreeGroup.of (0 : Fin 2)) ^ (2 : ℤ)⁆
/-- The standard two-generator, two-relator presentation of Thompson's group `F`. -/
abbrev ThompsonFPresented : Type :=
  PresentedGroup ({thompsonRelatorOne, thompsonRelatorTwo} : Set (FreeGroup (Fin 2)))

namespace ThompsonGroupFReal
/-- Canonical surjective homomorphism from `ThompsonFPresented` onto `ThompsonGroupFReal`. -/
noncomputable def presentedLift : ThompsonFPresented →* ThompsonGroupFReal :=
  PresentedGroup.toGroup (f := ![sigma, tau]) (by
    rintro r (rfl | rfl)
    · simpa [thompsonRelatorOne, commutatorElement_def] using commutator_rel_one
    · simpa [thompsonRelatorTwo, commutatorElement_def] using commutator_rel_two)
@[simp, grind =] theorem presentedLift_of_zero :
    presentedLift (PresentedGroup.of (0 : Fin 2)) = sigma := by simp [presentedLift]
@[simp, grind =] theorem presentedLift_of_one :
    presentedLift (PresentedGroup.of (1 : Fin 2)) = tau := by simp [presentedLift]
theorem presentedLift_surjective : Function.Surjective presentedLift := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← closure_sigma_tau_eq_top]
  refine (Subgroup.closure_le _).mpr ?_; rintro _ (rfl | rfl)
  · exact ⟨PresentedGroup.of (0 : Fin 2), presentedLift_of_zero⟩
  · exact ⟨PresentedGroup.of (1 : Fin 2), presentedLift_of_one⟩
end ThompsonGroupFReal

/-! ### 4. Unit-interval realization on $(0, 1)$ and the intertwining order isomorphism $\kappa$ -/

/-- Dyadic breakpoints $t_n = 1 - 2^{-(n+1)}$ ($n \ge 0$) and $t_n = 2^{n-1}$ ($n < 0$). -/
noncomputable def thompsonBreakpoint (n : ℤ) : ℝ :=
  if 0 ≤ n then 1 - (2 : ℝ) ^ (-(n + 1)) else (2 : ℝ) ^ (n - 1)
theorem thompsonBreakpoint_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    thompsonBreakpoint n = 1 - (2 : ℝ) ^ (-(n + 1)) := ite_eq_left_iff.mpr fun h ↦ absurd hn h
theorem thompsonBreakpoint_of_neg {n : ℤ} (hn : n < 0) :
    thompsonBreakpoint n = (2 : ℝ) ^ (n - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)
@[simp] theorem thompsonBreakpoint_zero : thompsonBreakpoint 0 = 1 / 2 := by
  rw [thompsonBreakpoint_of_nonneg le_rfl]; norm_num
@[simp] theorem thompsonBreakpoint_one : thompsonBreakpoint 1 = 3 / 4 := by
  rw [thompsonBreakpoint_of_nonneg zero_le_one]; norm_num
@[simp] theorem thompsonBreakpoint_two : thompsonBreakpoint 2 = 7 / 8 := by
  rw [thompsonBreakpoint_of_nonneg (by omega)]; norm_num
@[simp] theorem thompsonBreakpoint_neg_one : thompsonBreakpoint (-1) = 1 / 4 := by
  rw [thompsonBreakpoint_of_neg (by omega)]; norm_num
theorem thompsonBreakpoint_mem_Ioo (n : ℤ) : thompsonBreakpoint n ∈ Set.Ioo (0 : ℝ) 1 := by
  by_cases hn : 0 ≤ n
  · rw [thompsonBreakpoint_of_nonneg hn]
    have := zpow_pos (by norm_num : (0 : ℝ) < 2) (-(n + 1))
    have := zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega : -(n + 1) < 0)
    exact ⟨by linarith, by linarith⟩
  · rw [thompsonBreakpoint_of_neg (not_le.mp hn)]
    exact ⟨zpow_pos (by norm_num) _, zpow_lt_one_of_neg₀ (by norm_num) (by omega)⟩
theorem thompsonBreakpoint_mem_dyadicSubring (n : ℤ) :
    thompsonBreakpoint n ∈ dyadicSubring := by
  by_cases hn : 0 ≤ n
  · rw [thompsonBreakpoint_of_nonneg hn]
    exact dyadicSubring.sub_mem dyadicSubring.one_mem (two_zpow_mem_dyadicSubring _)
  · rw [thompsonBreakpoint_of_neg (not_le.mp hn)]; exact two_zpow_mem_dyadicSubring _
theorem thompsonBreakpoint_succ_sub (n : ℤ) :
    thompsonBreakpoint (n + 1) - thompsonBreakpoint n =
      if 0 ≤ n then (2 : ℝ) ^ (-(n + 2))
      else if n = -1 then 1 / 4 else (2 : ℝ) ^ (n - 1) := by
  have h2z : ∀ k : ℤ, (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := fun k ↦ by
    rw [zpow_add_one₀ two_ne_zero, mul_comm]
  split_ifs with hn0 hn1
  · rw [thompsonBreakpoint_of_nonneg (by omega), thompsonBreakpoint_of_nonneg hn0]
    have := h2z (-(n + 2)); rw [show -(n + 2) + 1 = -(n + 1) by omega] at this
    rw [show -(n + 1 + 1) = -(n + 2) by omega]; linarith
  · subst hn1; simp; norm_num
  · rw [thompsonBreakpoint_of_neg (by omega), thompsonBreakpoint_of_neg (not_le.mp hn0)]
    have := h2z (n - 1); rw [show n - 1 + 1 = n + 1 - 1 by omega] at this; linarith
theorem thompsonBreakpoint_lt_succ (n : ℤ) :
    thompsonBreakpoint n < thompsonBreakpoint (n + 1) := by
  have hpos : 0 < thompsonBreakpoint (n + 1) - thompsonBreakpoint n := by
    rw [thompsonBreakpoint_succ_sub]; split_ifs <;> [exact zpow_pos (by norm_num) _; norm_num;
      exact zpow_pos (by norm_num) _]
  linarith
theorem thompsonBreakpoint_strictMono : StrictMono thompsonBreakpoint :=
  strictMono_int_of_lt_succ thompsonBreakpoint_lt_succ
/-- Explicit piecewise-linear inverse of `thompsonKappa` mapping `ℝ` onto `(0, 1)`. -/
noncomputable def thompsonKappaInvVal (y : ℝ) : ℝ :=
  thompsonBreakpoint ⌊y⌋ +
    (y - ⌊y⌋) * (thompsonBreakpoint (⌊y⌋ + 1) - thompsonBreakpoint ⌊y⌋)
theorem thompsonKappaInvVal_of_mem_Icc {n : ℤ} {y : ℝ} (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    thompsonKappaInvVal y =
      thompsonBreakpoint n + (y - n) * (thompsonBreakpoint (n + 1) - thompsonBreakpoint n) := by
  rcases eq_or_lt_of_le hy.2 with rfl | hlt
  · rw [thompsonKappaInvVal, show ⌊(n : ℝ) + 1⌋ = n + 1 by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]]; push_cast; ring
  · simp only [thompsonKappaInvVal, Int.floor_eq_iff.mpr ⟨hy.1, hlt⟩]
theorem thompsonKappaInvVal_mem_Ioo (y : ℝ) : thompsonKappaInvVal y ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlo := (thompsonBreakpoint_mem_Ioo ⌊y⌋).1
  have hhi := (thompsonBreakpoint_mem_Ioo (⌊y⌋ + 1)).2
  have hstep := sub_pos.mpr (thompsonBreakpoint_lt_succ ⌊y⌋)
  have hfr1 : y - ⌊y⌋ < 1 := by linarith [Int.lt_floor_add_one y]
  exact ⟨by dsimp only [thompsonKappaInvVal]
            linarith [mul_nonneg (sub_nonneg.mpr (Int.floor_le y)) hstep.le],
    by dsimp only [thompsonKappaInvVal]; linarith [mul_lt_mul_of_pos_right hfr1 hstep]⟩
theorem thompsonKappaInvVal_strictMono : StrictMono thompsonKappaInvVal := by
  intro y₁ y₂ hy
  have hstep₁ := sub_pos.mpr (thompsonBreakpoint_lt_succ ⌊y₁⌋)
  have hstep₂ := sub_pos.mpr (thompsonBreakpoint_lt_succ ⌊y₂⌋)
  rcases eq_or_lt_of_le (Int.floor_mono hy.le) with heq | hlt
  · dsimp only [thompsonKappaInvVal]; rw [heq]
    have hlt' : y₁ - ⌊y₂⌋ < y₂ - ⌊y₂⌋ := by linarith
    linarith [mul_lt_mul_of_pos_right hlt' hstep₂]
  · have hfr₁ : y₁ - ⌊y₁⌋ < 1 := by linarith [Int.lt_floor_add_one y₁]
    have h1 : thompsonKappaInvVal y₁ < thompsonBreakpoint (⌊y₁⌋ + 1) := by
      dsimp only [thompsonKappaInvVal]; linarith [mul_lt_mul_of_pos_right hfr₁ hstep₁]
    have h2 := thompsonBreakpoint_strictMono.monotone (show ⌊y₁⌋ + 1 ≤ ⌊y₂⌋ by omega)
    have h3 : thompsonBreakpoint ⌊y₂⌋ ≤ thompsonKappaInvVal y₂ := by
      dsimp only [thompsonKappaInvVal]
      linarith [mul_nonneg (sub_nonneg.mpr (Int.floor_le y₂)) hstep₂.le]
    exact h1.trans_le (h2.trans h3)
theorem exists_mem_Icc_thompsonBreakpoint {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ n : ℤ, x ∈ Set.Icc (thompsonBreakpoint n) (thompsonBreakpoint (n + 1)) := by
  have hp : ∀ k : ℕ, (2 : ℝ) ^ (-((k : ℤ) + 1)) ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  by_cases hx0 : 1 / 2 ≤ x
  · obtain ⟨k, hk⟩ :=
      exists_pow_lt_of_lt_one (sub_pos.mpr hx.2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hex : ∃ m : ℕ, x ≤ thompsonBreakpoint m :=
      ⟨k, by rw [thompsonBreakpoint_of_nonneg (Nat.cast_nonneg k)]; linarith [hp k]⟩
    classical
    let m := Nat.find hex; have hm : x ≤ thompsonBreakpoint m := Nat.find_spec hex
    cases hm0 : m with
    | zero => rw [hm0] at hm; exact ⟨0, by simpa using hx0, by simp at hm ⊢; linarith⟩
    | succ j =>
      rw [hm0] at hm
      exact ⟨j, le_of_not_ge (Nat.find_min hex (show j < m by omega)),
        by simpa [Nat.cast_succ] using hm⟩
  · push Not at hx0
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx.1 (by norm_num : (1 / 2 : ℝ) < 1)
    have hex : ∃ m : ℕ, thompsonBreakpoint (-(m : ℤ) - 1) ≤ x := ⟨k, by
      rw [thompsonBreakpoint_of_neg (by omega)]
      have hle : (2 : ℝ) ^ (-(k : ℤ) - 1 - 1) ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith⟩
    classical
    let m := Nat.find hex; have hm : thompsonBreakpoint (-(m : ℤ) - 1) ≤ x := Nat.find_spec hex
    cases hm0 : m with
    | zero => rw [hm0] at hm; exact ⟨-1, by simpa using hm, by simpa using hx0.le⟩
    | succ j =>
      rw [hm0] at hm; refine ⟨-((j + 1 : ℕ) : ℤ) - 1, hm, ?_⟩
      rw [show (-((j + 1 : ℕ) : ℤ) - 1) + 1 = -(j : ℤ) - 1 by push_cast; omega]
      exact le_of_not_ge (Nat.find_min hex (show j < m by omega))
theorem thompsonKappaInvVal_piece_inv {n : ℤ} {x : ℝ}
    (hx : x ∈ Set.Icc (thompsonBreakpoint n) (thompsonBreakpoint (n + 1))) :
    thompsonKappaInvVal ((x - thompsonBreakpoint n) /
      (thompsonBreakpoint (n + 1) - thompsonBreakpoint n) + n) = x := by
  have hstep := sub_pos.mpr (thompsonBreakpoint_lt_succ n)
  set d := thompsonBreakpoint (n + 1) - thompsonBreakpoint n
  have h0 := div_nonneg (sub_nonneg.mpr hx.1) hstep.le
  have h1 : (x - thompsonBreakpoint n) / d ≤ 1 := (div_le_one hstep).mpr (by linarith [hx.2])
  rw [thompsonKappaInvVal_of_mem_Icc (n := n) ⟨by linarith, by linarith⟩]
  have hne : d ≠ 0 := hstep.ne'; field_simp; ring
/-- Piecewise-affine order isomorphism $\kappa : (0, 1) \simeq_o \mathbb{R}$. -/
noncomputable def thompsonKappa : Set.Ioo (0 : ℝ) 1 ≃o ℝ :=
  (StrictMono.orderIsoOfSurjective
    (fun y ↦ (⟨thompsonKappaInvVal y, thompsonKappaInvVal_mem_Ioo y⟩ : Set.Ioo (0 : ℝ) 1))
    (fun _ _ h ↦ thompsonKappaInvVal_strictMono h) fun x ↦
      let ⟨_, hn⟩ := exists_mem_Icc_thompsonBreakpoint x.property
      ⟨_, Subtype.ext (thompsonKappaInvVal_piece_inv hn)⟩).symm
theorem thompsonKappa_symm_apply (y : ℝ) :
    (thompsonKappa.symm y : ℝ) = thompsonBreakpoint ⌊y⌋ +
      (y - ⌊y⌋) * (thompsonBreakpoint (⌊y⌋ + 1) - thompsonBreakpoint ⌊y⌋) := rfl
theorem thompsonKappa_symm_apply_of_mem_Icc {n : ℤ} {y : ℝ}
    (hy : y ∈ Set.Icc (n : ℝ) (n + 1)) :
    (thompsonKappa.symm y : ℝ) =
      thompsonBreakpoint n + (y - n) * (thompsonBreakpoint (n + 1) - thompsonBreakpoint n) :=
  thompsonKappaInvVal_of_mem_Icc hy
theorem thompsonKappa_apply_of_mem_Icc (x : Set.Ioo (0 : ℝ) 1) {n : ℤ}
    (hx : (x : ℝ) ∈ Set.Icc (thompsonBreakpoint n) (thompsonBreakpoint (n + 1))) :
    thompsonKappa x = ((x : ℝ) - thompsonBreakpoint n) /
      (thompsonBreakpoint (n + 1) - thompsonBreakpoint n) + n :=
  thompsonKappa.eq_symm_apply.mp (Subtype.ext (thompsonKappaInvVal_piece_inv hx)).symm
/-- Restriction of $\kappa$ to $D \simeq_o \mathbb{Z}[1/2]$. -/
noncomputable def thompsonKappaDyadic : UnitDyadicRational ≃o DyadicRational where
  toFun x := ⟨thompsonKappa x.toIoo, by
    obtain ⟨n, hn⟩ := exists_mem_Icc_thompsonBreakpoint x.mem_Ioo
    rw [thompsonKappa_apply_of_mem_Icc x.toIoo hn, div_eq_mul_inv]
    have hinv : (thompsonBreakpoint (n + 1) - thompsonBreakpoint n)⁻¹ ∈ dyadicSubring := by
      rw [thompsonBreakpoint_succ_sub]; split_ifs
      · rw [← zpow_neg]; exact two_zpow_mem_dyadicSubring _
      · exact ⟨4, 0, by norm_num⟩
      · rw [← zpow_neg]; exact two_zpow_mem_dyadicSubring _
    exact dyadicSubring.add_mem (dyadicSubring.mul_mem
      (dyadicSubring.sub_mem x.mem_dyadic (thompsonBreakpoint_mem_dyadicSubring n)) hinv)
      (intCast_mem dyadicSubring n)⟩
  invFun y := ⟨(thompsonKappa.symm (y : ℝ) : ℝ), (thompsonKappa.symm (y : ℝ)).property, by
    rw [thompsonKappa_symm_apply]
    exact dyadicSubring.add_mem (thompsonBreakpoint_mem_dyadicSubring ⌊(y : ℝ)⌋)
      (dyadicSubring.mul_mem
        (dyadicSubring.sub_mem y.property (intCast_mem dyadicSubring ⌊(y : ℝ)⌋))
        (dyadicSubring.sub_mem (thompsonBreakpoint_mem_dyadicSubring (⌊(y : ℝ)⌋ + 1))
          (thompsonBreakpoint_mem_dyadicSubring ⌊(y : ℝ)⌋)))⟩
  left_inv x := by ext; exact congrArg Subtype.val (thompsonKappa.symm_apply_apply x.toIoo)
  right_inv y := by ext; exact thompsonKappa.apply_symm_apply (y : ℝ)
  map_rel_iff' := thompsonKappa.map_rel_iff
@[simp, grind =] theorem val_thompsonKappaDyadic_apply (x : UnitDyadicRational) :
    (thompsonKappaDyadic x : ℝ) = thompsonKappa x.toIoo := rfl
@[simp, grind =] theorem val_thompsonKappaDyadic_symm_apply (y : DyadicRational) :
    (thompsonKappaDyadic.symm y).val = (thompsonKappa.symm (y : ℝ) : ℝ) := rfl
/-- First standard generator of Thompson's group `F` on `(0, 1)`. -/
noncomputable def thompsonSigmaUnit : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨if x.val ≤ 1 / 2 then x.val / 2 else if x.val ≤ 3 / 4 then x.val - 1 / 4
    else 2 * x.val - 1, by rcases x with ⟨x, hx0, hx1⟩; split_ifs <;> constructor <;> linarith⟩
  invFun x := ⟨if x.val ≤ 1 / 4 then 2 * x.val else if x.val ≤ 1 / 2 then x.val + 1 / 4
    else (x.val + 1) / 2,
    by rcases x with ⟨x, hx0, hx1⟩; split_ifs <;> constructor <;> linarith⟩
  left_inv x := by ext; dsimp only; split_ifs <;> linarith
  right_inv x := by ext; dsimp only; split_ifs <;> linarith
  map_rel_iff' := by
    intro a b; change (if a.val ≤ _ then _ else _) ≤ (if b.val ≤ _ then _ else _) ↔ a.val ≤ b.val
    split_ifs <;> constructor <;> intro h <;> linarith
/-- Second standard generator of Thompson's group `F` on `(0, 1)`. -/
noncomputable def thompsonTauUnit : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1 where
  toFun x := ⟨if x.val ≤ 1 / 2 then x.val else if x.val ≤ 3 / 4 then x.val / 2 + 1 / 4
    else if x.val ≤ 7 / 8 then x.val - 1 / 8 else 2 * x.val - 1,
    by rcases x with ⟨x, hx0, hx1⟩; split_ifs <;> constructor <;> linarith⟩
  invFun x := ⟨if x.val ≤ 1 / 2 then x.val else if x.val ≤ 5 / 8 then 2 * x.val - 1 / 2
    else if x.val ≤ 3 / 4 then x.val + 1 / 8 else (x.val + 1) / 2,
    by rcases x with ⟨x, hx0, hx1⟩; split_ifs <;> constructor <;> linarith⟩
  left_inv x := by ext; dsimp only; split_ifs <;> linarith
  right_inv x := by ext; dsimp only; split_ifs <;> linarith
  map_rel_iff' := by
    intro a b; change (if a.val ≤ _ then _ else _) ≤ (if b.val ≤ _ then _ else _) ↔ a.val ≤ b.val
    split_ifs <;> constructor <;> intro h <;> linarith
theorem thompsonKappa_symm_two_mul_sub_one {y : ℝ} (hy : 1 ≤ y) :
    2 * (thompsonKappa.symm y : ℝ) - 1 = (thompsonKappa.symm (y - 1) : ℝ) := by
  have h1 : ∀ k : ℤ, 1 ≤ k → 2 * thompsonBreakpoint k - 1 = thompsonBreakpoint (k - 1) := by
    intro k hk
    rw [thompsonBreakpoint_of_nonneg (by omega), thompsonBreakpoint_of_nonneg (by omega)]
    have : 2 * (2 : ℝ) ^ (-(k + 1)) = (2 : ℝ) ^ (-(k - 1 + 1)) := by
      rw [show -(k - 1 + 1) = -(k + 1) + 1 by omega, zpow_add_one₀ two_ne_zero, mul_comm]
    linarith
  rw [thompsonKappa_symm_apply, thompsonKappa_symm_apply, show ⌊y - 1⌋ = ⌊y⌋ - 1 by simp]
  set n : ℤ := ⌊y⌋
  have hn : 1 ≤ n := Int.le_floor.mpr (by simpa using hy)
  have hb1 := h1 n hn; have hb2 := h1 (n + 1) (by omega)
  rw [show n + 1 - 1 = n by omega] at hb2
  rw [show y - 1 - ((n - 1 : ℤ) : ℝ) = y - n by push_cast; ring, show n - 1 + 1 = n by omega,
    ← hb1, ← hb2]; ring
@[simp] theorem thompsonKappa_conj_sigmaUnit :
    (thompsonKappa.symm.trans thompsonSigmaUnit).trans thompsonKappa = thompsonSigmaReal := by
  ext y; rw [OrderIso.trans_apply, OrderIso.trans_apply, ← OrderIso.eq_symm_apply]
  apply Subtype.ext; change (if (thompsonKappa.symm y : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [thompsonSigmaReal_apply]
  by_cases hy0 : y ≤ 0
  · have hle : (thompsonKappa.symm y : ℝ) ≤ 1 / 2 :=
      (show (thompsonKappa.symm 0 : ℝ) = 1 / 2 by rw [thompsonKappa_symm_apply]; simp) ▸
        thompsonKappa.symm.monotone hy0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    rcases eq_or_lt_of_le hy0 with rfl | hlt
    · rw [thompsonKappa_symm_apply, thompsonKappa_symm_apply]; simp; norm_num
    · rw [thompsonKappa_symm_apply, thompsonKappa_symm_apply,
        show ⌊y - 1⌋ = ⌊y⌋ - 1 by simp]
      set n : ℤ := ⌊y⌋
      have hn : n ≤ -1 := by have : ⌊y⌋ < 0 := Int.floor_lt.mpr (by simpa); omega
      have hh : ∀ k : ℤ, k ≤ -1 → thompsonBreakpoint k / 2 = thompsonBreakpoint (k - 1) :=
        fun k hk ↦ by
          rw [thompsonBreakpoint_of_neg (by omega), thompsonBreakpoint_of_neg (by omega),
            div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
            ← zpow_add₀ two_ne_zero]; rfl
      have hb1 := hh n hn
      have hb2 : thompsonBreakpoint (n + 1) / 2 = thompsonBreakpoint n := by
        by_cases hn1 : n = -1 <;> [ (rw [hn1]; simp; norm_num); simpa using hh (n + 1) (by omega) ]
      rw [show y - 1 - ((n - 1 : ℤ) : ℝ) = y - n by push_cast; ring,
        show n - 1 + 1 = n by omega, ← hb1, ← hb2]; ring
  · push Not at hy0; by_cases hy1 : y ≤ 1
    · have hk1 : (thompsonKappa.symm y : ℝ) = 1 / 2 + y / 4 := by
        rw [thompsonKappa_symm_apply_of_mem_Icc (n := 0) ⟨by simpa using hy0.le, by simpa⟩]
        simp; ring
      have hk2 : (thompsonKappa.symm (y - 1) : ℝ) = 1 / 4 + y / 4 := by
        rw [thompsonKappa_symm_apply_of_mem_Icc (n := -1)
          ⟨by norm_num; linarith, by norm_num; linarith⟩]; simp; ring
      rw [hk1, hk2]; split_ifs <;> linarith
    · push Not at hy1
      have hgt : 3 / 4 < (thompsonKappa.symm y : ℝ) :=
        (show (thompsonKappa.symm 1 : ℝ) = 3 / 4 by rw [thompsonKappa_symm_apply]; simp) ▸
          thompsonKappa.symm.strictMono hy1
      split_ifs <;> [linarith; linarith; exact thompsonKappa_symm_two_mul_sub_one hy1.le]
@[simp] theorem thompsonKappa_conj_tauUnit :
    (thompsonKappa.symm.trans thompsonTauUnit).trans thompsonKappa = thompsonTauReal := by
  ext y; rw [OrderIso.trans_apply, OrderIso.trans_apply, ← OrderIso.eq_symm_apply]
  apply Subtype.ext; change (if (thompsonKappa.symm y : ℝ) ≤ 1 / 2 then _ else _) = _
  by_cases hy0 : y ≤ 0
  · have hle : (thompsonKappa.symm y : ℝ) ≤ 1 / 2 :=
      (show (thompsonKappa.symm 0 : ℝ) = 1 / 2 by rw [thompsonKappa_symm_apply]; simp) ▸
        thompsonKappa.symm.monotone hy0
    rw [thompsonTauReal_of_nonpos hy0]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
  · push Not at hy0; by_cases hy2 : y ≤ 2
    · have hk2 : (thompsonKappa.symm (thompsonTauReal y) : ℝ) = 1 / 2 + y / 8 := by
        rw [thompsonTauReal_of_mem_Icc hy0.le hy2, thompsonKappa_symm_apply_of_mem_Icc (n := 0)
          ⟨by norm_num; linarith, by norm_num; linarith⟩]; simp; ring
      by_cases hy1 : y ≤ 1
      · have hk1 : (thompsonKappa.symm y : ℝ) = 1 / 2 + y / 4 := by
          rw [thompsonKappa_symm_apply_of_mem_Icc (n := 0) ⟨by simpa using hy0.le, by simpa⟩]
          simp; ring
        rw [hk1, hk2]; split_ifs <;> linarith
      · push Not at hy1
        have hk1 : (thompsonKappa.symm y : ℝ) = 3 / 4 + (y - 1) / 8 := by
          rw [thompsonKappa_symm_apply_of_mem_Icc (n := 1)
            ⟨by norm_num; exact hy1.le, by norm_num; exact hy2⟩]; simp; ring
        rw [hk1, hk2]; split_ifs <;> linarith
    · push Not at hy2
      have hgt : 7 / 8 < (thompsonKappa.symm y : ℝ) :=
        (show (thompsonKappa.symm 2 : ℝ) = 7 / 8 by rw [thompsonKappa_symm_apply]; simp) ▸
          thompsonKappa.symm.strictMono hy2
      rw [thompsonTauReal_of_two_le hy2.le]
      split_ifs <;> [linarith; linarith; linarith;
        exact thompsonKappa_symm_two_mul_sub_one (by linarith)]

/-- Unit-interval realization $F_{(0, 1)} = \langle \sigma_I, \tau_I \rangle$. -/
noncomputable def ThompsonGroupFUnit : Subgroup (Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) :=
  Subgroup.closure {thompsonSigmaUnit, thompsonTauUnit}

namespace ThompsonGroupFUnit
/-- First generator of `ThompsonGroupFUnit`, corresponding to `thompsonSigmaUnit`. -/
noncomputable def sigma : ThompsonGroupFUnit :=
  ⟨thompsonSigmaUnit, Subgroup.subset_closure (by simp)⟩
/-- Second generator of `ThompsonGroupFUnit`, corresponding to `thompsonTauUnit`. -/
noncomputable def tau : ThompsonGroupFUnit :=
  ⟨thompsonTauUnit, Subgroup.subset_closure (by simp)⟩
@[simp, grind =] theorem coe_sigma :
    (sigma : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) = thompsonSigmaUnit := rfl
@[simp, grind =] theorem coe_tau :
    (tau : Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) = thompsonTauUnit := rfl

/-- Conjugation isomorphism `(Set.Ioo (0 : ℝ) 1 ≃o _) ≃* (ℝ ≃o ℝ)` via `thompsonKappa`. -/
noncomputable def kappaConjMulEquiv :
    (Set.Ioo (0 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1) ≃* (ℝ ≃o ℝ) where
  toFun f := (thompsonKappa.symm.trans f).trans thompsonKappa
  invFun g := (thompsonKappa.trans g).trans thompsonKappa.symm
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp
  map_mul' f g := by ext y; simp [RelIso.mul_apply]
theorem map_kappaConjMulEquiv :
    ThompsonGroupFUnit.map kappaConjMulEquiv.toMonoidHom = ThompsonGroupFReal := by
  rw [ThompsonGroupFUnit, MonoidHom.map_closure]; congr 1; ext g
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, rfl | rfl, rfl⟩
            exacts [Or.inl thompsonKappa_conj_sigmaUnit, Or.inr thompsonKappa_conj_tauUnit],
    by rintro (rfl | rfl)
       exacts [⟨_, Or.inl rfl, thompsonKappa_conj_sigmaUnit⟩,
         ⟨_, Or.inr rfl, thompsonKappa_conj_tauUnit⟩]⟩

/-- Canonical isomorphism `ThompsonGroupFUnit ≃* ThompsonGroupFReal` via `thompsonKappa`. -/
noncomputable def mulEquivReal : ThompsonGroupFUnit ≃* ThompsonGroupFReal :=
  (kappaConjMulEquiv.subgroupMap ThompsonGroupFUnit).trans
    (MulEquiv.subgroupCongr map_kappaConjMulEquiv)
@[simp] theorem mulEquivReal_apply_coe (g : ThompsonGroupFUnit) :
    (mulEquivReal g : ℝ ≃o ℝ) = (thompsonKappa.symm.trans g.val).trans thompsonKappa := rfl
@[simp] theorem mulEquivReal_sigma : mulEquivReal sigma = ThompsonGroupFReal.sigma := by
  ext y; simp [mulEquivReal_apply_coe, thompsonKappa_conj_sigmaUnit]
@[simp] theorem mulEquivReal_tau : mulEquivReal tau = ThompsonGroupFReal.tau := by
  ext y; simp [mulEquivReal_apply_coe, thompsonKappa_conj_tauUnit]
end ThompsonGroupFUnit

/-! ### 5. Strong transitivity and density of Thompson's group $F$ on dyadic rationals -/

namespace ThompsonGroupFReal

theorem dyadic_invariant_generators :
    ∀ g ∈ ThompsonGroupFReal, (∀ x ∈ dyadicSubring, g x ∈ dyadicSubring) ∧
      (∀ x ∈ dyadicSubring, g.symm x ∈ dyadicSubring) := fun g hg ↦
  Subgroup.closure_induction (p := fun g _ ↦
      (∀ x ∈ dyadicSubring, g x ∈ dyadicSubring) ∧
        (∀ x ∈ dyadicSubring, g.symm x ∈ dyadicSubring))
    (by rintro g (rfl | rfl)
        · exact ⟨fun x hx ↦ dyadicSubring.sub_mem hx dyadicSubring.one_mem,
            fun x hx ↦ dyadicSubring.add_mem hx dyadicSubring.one_mem⟩
        · refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
          · rw [thompsonTauReal_apply]; split_ifs <;>
              [exact hx; simpa using div_two_pow_mem_dyadicSubring hx 1;
                exact dyadicSubring.sub_mem hx dyadicSubring.one_mem]
          · rw [thompsonTauReal_symm_apply]; split_ifs <;>
              [exact hx; simpa [mul_comm] using mul_two_zpow_mem_dyadicSubring hx 1;
                exact dyadicSubring.add_mem hx dyadicSubring.one_mem])
    ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩
    (fun _ _ _ _ hf hh ↦ ⟨fun x hx ↦ hf.1 _ (hh.1 x hx), fun x hx ↦ hh.2 _ (hf.2 x hx)⟩)
    (fun _ _ hf ↦ ⟨hf.2, hf.1⟩) hg

/-- Restriction of `ThompsonGroupFReal` to order automorphisms of `DyadicRational`. -/
noncomputable def toDyadicOrderIsoHom :
    ThompsonGroupFReal →* (DyadicRational ≃o DyadicRational) where
  toFun g :=
    { toFun := fun x ↦ ⟨g.val (x : ℝ),
      (dyadic_invariant_generators g.val g.property).1 x x.property⟩
      invFun := fun x ↦ ⟨g.val.symm (x : ℝ),
        (dyadic_invariant_generators g.val g.property).2 x x.property⟩
      left_inv := fun x ↦ by ext; exact g.val.symm_apply_apply x
      right_inv := fun x ↦ by ext; exact g.val.apply_symm_apply x
      map_rel_iff' := fun {a b} ↦ g.val.map_rel_iff }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
@[simp, grind =] theorem val_toDyadicOrderIsoHom_apply (g : ThompsonGroupFReal)
    (x : DyadicRational) : (toDyadicOrderIsoHom g x : ℝ) = g.val (x : ℝ) := rfl
theorem toDyadicOrderIsoHom_injective : Function.Injective toDyadicOrderIsoHom := by
  intro g₁ g₂ h; apply Subtype.ext; refine OrderIso.eq_of_eqOn_dyadicSubring fun x hx ↦ ?_
  simpa using congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩)
noncomputable instance instMulActionDyadic : MulAction ThompsonGroupFReal DyadicRational :=
  MulAction.compHom DyadicRational toDyadicOrderIsoHom
@[simp, grind =] theorem val_smul_dyadic (g : ThompsonGroupFReal) (x : DyadicRational) :
    ((g • x : DyadicRational) : ℝ) = g.val (x : ℝ) := rfl
instance instFaithfulSMulDyadic : FaithfulSMul ThompsonGroupFReal DyadicRational where
  eq_of_smul_eq_smul h := toDyadicOrderIsoHom_injective (RelIso.ext h)
/-- Image of `ThompsonGroupFReal` inside `DyadicRational ≃o DyadicRational`. -/
noncomputable def dyadicSubgroup : Subgroup (DyadicRational ≃o DyadicRational) :=
  toDyadicOrderIsoHom.range
theorem exists_mem_fix_nonpos_apply_nat :
    ∀ m : ℕ, 1 ≤ m → ∃ h : ThompsonGroupFReal,
      (∀ z : ℝ, z ≤ 0 → (h : ℝ ≃o ℝ) z = z) ∧ (h : ℝ ≃o ℝ) m = 1 := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base => exact ⟨1, fun _ _ ↦ rfl, by simp⟩
  | succ k hk ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact ⟨tau, fun _ ↦ thompsonTauReal_of_nonpos, by
        change thompsonTauReal 2 = 1; rw [thompsonTauReal_of_two_le le_rfl]; norm_num⟩
    · obtain ⟨h', hfix', hm'⟩ := ih; refine ⟨h' * tau, fun z hz ↦ ?_, ?_⟩
      · simp only [Subgroup.coe_mul, RelIso.mul_apply, coe_tau]
        rw [thompsonTauReal_of_nonpos hz]; exact hfix' z hz
      · simp only [Subgroup.coe_mul, RelIso.mul_apply, coe_tau]
        rw [thompsonTauReal_of_two_le (by exact_mod_cast (show 2 ≤ k + 1 by omega)),
          show ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) by push_cast; ring, hm']
theorem exists_mem_fix_nonpos_apply_dyadic :
    ∀ (k : ℕ) (m : ℤ), 0 < (m : ℝ) / (2 : ℝ) ^ k → ∃ h : ThompsonGroupFReal,
      (∀ z : ℝ, z ≤ 0 → (h : ℝ ≃o ℝ) z = z) ∧
        (h : ℝ ≃o ℝ) ((m : ℝ) / (2 : ℝ) ^ k) = 1 := by
  intro k; induction k with
  | zero =>
    intro m hm; simp only [pow_zero, div_one] at hm ⊢
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hm
    lift m to ℕ using hm0.le
    exact exists_mem_fix_nonpos_apply_nat m (by omega)
  | succ k ih =>
    intro m hu; set u : ℝ := (m : ℝ) / (2 : ℝ) ^ (k + 1); set c : ℤ := ⌊u⌋
    have hc0 : 0 ≤ c := Int.floor_nonneg.mpr hu.le
    have hcu : (c : ℝ) ≤ u := Int.floor_le u
    have huc1 : u ≤ (c : ℝ) + 1 := (Int.lt_floor_add_one u).le
    let gc_inv : ThompsonGroupFReal := sigma ^ (-c) * tau⁻¹ * sigma ^ c
    have hgc_fix : ∀ z : ℝ, z ≤ 0 → (gc_inv : ℝ ≃o ℝ) z = z := fun z hz ↦ by
      have : (0 : ℝ) ≤ c := by exact_mod_cast hc0
      simp only [gc_inv, Subgroup.coe_mul, Subgroup.coe_zpow, InvMemClass.coe_inv, coe_sigma,
        coe_tau, RelIso.mul_apply, thompsonSigmaReal_zpow_apply]
      change thompsonTauReal.symm (z - c) - ((-c : ℤ) : ℝ) = z
      rw [thompsonTauReal_symm_apply]; push_cast; split_ifs <;> linarith
    have hgc_2u : (gc_inv : ℝ ≃o ℝ) u = 2 * u - c := by
      simp only [gc_inv, Subgroup.coe_mul, Subgroup.coe_zpow, InvMemClass.coe_inv, coe_sigma,
        coe_tau, RelIso.mul_apply, thompsonSigmaReal_zpow_apply]
      change thompsonTauReal.symm (u - c) - ((-c : ℤ) : ℝ) = 2 * u - c
      rw [thompsonTauReal_symm_apply]; push_cast; split_ifs <;> linarith
    have hgc_u : (gc_inv : ℝ ≃o ℝ) u =
        ((m - c * (2 : ℤ) ^ k : ℤ) : ℝ) / (2 : ℝ) ^ k := by
      rw [hgc_2u]; dsimp only [u]; have hk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [pow_succ]; push_cast; field_simp
    have hpos' : 0 < ((m - c * (2 : ℤ) ^ k : ℤ) : ℝ) / (2 : ℝ) ^ k := by
      rw [← hgc_u, hgc_2u]; rcases eq_or_lt_of_le hc0 with hcz | hc1
      · rw [← hcz]; simp [hu]
      · have : (1 : ℝ) ≤ c := by exact_mod_cast hc1
        linarith
    obtain ⟨h', hfix', hm'⟩ := ih (m - c * (2 : ℤ) ^ k) hpos'
    exact ⟨h' * gc_inv, fun z hz ↦ by
        simp only [Subgroup.coe_mul, RelIso.mul_apply]; rw [hgc_fix z hz]; exact hfix' z hz,
      by simp only [Subgroup.coe_mul, RelIso.mul_apply]; rw [hgc_u]; exact hm'⟩
theorem exists_mem_fix_le_apply_eq_add_one (a : ℤ) (x : DyadicRational)
    (hax : (a : ℝ) < (x : ℝ)) :
    ∃ h : ThompsonGroupFReal,
      (∀ z : ℝ, z ≤ a → (h : ℝ ≃o ℝ) z = z) ∧
        (h : ℝ ≃o ℝ) (x : ℝ) = a + 1 := by
  rcases dyadicSubring.sub_mem x.property (intCast_mem dyadicSubring a) with ⟨m, k, hmk⟩
  obtain ⟨h₀, hfix₀, hx₀⟩ := exists_mem_fix_nonpos_apply_dyadic k m (by linarith)
  refine ⟨sigma ^ (-a) * h₀ * sigma ^ a, fun z hz ↦ ?_, ?_⟩
  · simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma, RelIso.mul_apply,
      thompsonSigmaReal_zpow_apply]
    rw [hfix₀ (z - a) (by linarith)]; push_cast; ring
  · simp only [Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma, RelIso.mul_apply,
      thompsonSigmaReal_zpow_apply]
    rw [hmk, hx₀]; push_cast; ring

theorem exists_smul_strictMono_eq_nat :
    ∀ (n : ℕ) (x : Fin n → DyadicRational), StrictMono x →
      ∃ g : ThompsonGroupFReal, ∀ i : Fin n, g • x i = (i : ℕ) := by
  intro n; induction n with
  | zero => exact fun _ _ ↦ ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    intro x hx; cases n with
    | zero =>
      let a : ℤ := ⌊(x 0 : ℝ)⌋ - 1
      obtain ⟨h, -, hhx⟩ := exists_mem_fix_le_apply_eq_add_one a (x 0)
        (by dsimp only [a]; push_cast; linarith [Int.floor_le (x 0 : ℝ)])
      refine ⟨sigma ^ (a + 1) * h, fun i ↦ ?_⟩; fin_cases i; ext
      simp only [Fin.zero_eta, val_smul_dyadic, Subgroup.coe_mul, Subgroup.coe_zpow, coe_sigma,
        RelIso.mul_apply, thompsonSigmaReal_zpow_apply, Nat.cast_zero, ZeroMemClass.coe_zero]
      rw [hhx]; push_cast; ring
    | succ m =>
      obtain ⟨g₁, hg₁⟩ := ih (fun j ↦ x j.castSucc)
        (hx.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h)
      let yLast : DyadicRational := g₁ • x (Fin.last (m + 1))
      have hlt_last : ((m : ℤ) : ℝ) < (yLast : ℝ) := by
        have hprev : ((g₁ • x (Fin.last m).castSucc : DyadicRational) : ℝ) = (m : ℝ) := by
          simpa using congrArg Subtype.val (hg₁ (Fin.last m))
        have hlt_idx : (Fin.last m).castSucc < Fin.last (m + 1) := by simp [Fin.lt_def]
        have h1 : ((g₁ • x (Fin.last m).castSucc : DyadicRational) : ℝ) < (yLast : ℝ) :=
          g₁.val.strictMono (hx hlt_idx)
        simpa [hprev] using h1
      obtain ⟨h, hfix, hhy⟩ := exists_mem_fix_le_apply_eq_add_one (m : ℤ) yLast hlt_last
      refine ⟨h * g₁, fun i ↦ ?_⟩; cases i using Fin.lastCases with
      | last =>
        ext; simp only [mul_smul, val_smul_dyadic, Fin.val_last, Nat.cast_add, Nat.cast_one]
        simpa [yLast] using hhy
      | cast j =>
        ext; simp only [mul_smul, val_smul_dyadic, hg₁ j, Fin.val_castSucc]
        simpa using hfix (j : ℝ) (by exact_mod_cast Nat.lt_succ_iff.mp j.isLt)

theorem exists_smul_strictMono_eq {n : ℕ} {x y : Fin n → DyadicRational}
    (hx : StrictMono x) (hy : StrictMono y) :
    ∃ g : ThompsonGroupFReal, ∀ i : Fin n, g • x i = y i := by
  obtain ⟨g₁, hg₁⟩ := exists_smul_strictMono_eq_nat n x hx
  obtain ⟨g₂, hg₂⟩ := exists_smul_strictMono_eq_nat n y hy
  exact ⟨g₂⁻¹ * g₁, fun i ↦ by rw [mul_smul, hg₁ i, ← hg₂ i, inv_smul_smul]⟩
theorem isStronglyTransitive_dyadic :
    MulAction.IsStronglyTransitive ThompsonGroupFReal DyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding
    (fun g ↦ (toDyadicOrderIsoHom g).monotone)).mpr fun _ x y ↦
      exists_smul_strictMono_eq x.strictMono y.strictMono
theorem _root_.DyadicRational.isStronglyTransitive_orderIso :
    MulAction.IsStronglyTransitive (DyadicRational ≃o DyadicRational) DyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.monotone)).mpr
    fun _ x y ↦ let ⟨g, hg⟩ := exists_smul_strictMono_eq x.strictMono y.strictMono
      ⟨toDyadicOrderIsoHom g, hg⟩
theorem isStronglyTransitive_dyadicSubgroup :
    MulAction.IsStronglyTransitive dyadicSubgroup DyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.val.monotone)).mpr
    fun _ x y ↦ let ⟨g, hg⟩ := exists_smul_strictMono_eq x.strictMono y.strictMono
      ⟨⟨toDyadicOrderIsoHom g, g, rfl⟩, hg⟩
theorem topologicalClosure_dyadicPermSubgroup :
    (dyadicSubgroup.map OrderIso.toPermHom).topologicalClosure =
      OrderIso.permSubgroup DyadicRational :=
  OrderIso.topologicalClosure_map_toPermHom_of_isStronglyTransitive
    isStronglyTransitive_dyadicSubgroup
/-- Embedding of `ThompsonGroupFReal` into `OrderIso.permSubgroup DyadicRational`. -/
noncomputable def toDyadicPermSubgroupHom :
    ThompsonGroupFReal →* OrderIso.permSubgroup DyadicRational :=
  (OrderIso.permSubgroupMulEquiv DyadicRational).toMonoidHom.comp toDyadicOrderIsoHom
theorem denseRange_toDyadicPermSubgroupHom : DenseRange toDyadicPermSubgroupHom := by
  have h1 := OrderIso.denseRange_subgroupToPermSubgroupHom_of_isStronglyTransitive
    isStronglyTransitive_dyadicSubgroup
  have hrange : Set.range toDyadicPermSubgroupHom =
      Set.range (OrderIso.subgroupToPermSubgroupHom dyadicSubgroup) := by
    ext σ; exact ⟨fun ⟨g, h⟩ ↦ ⟨⟨toDyadicOrderIsoHom g, g, rfl⟩, h⟩,
      fun ⟨⟨_, g, rfl⟩, h⟩ ↦ ⟨g, h⟩⟩
  rwa [DenseRange, hrange]
end ThompsonGroupFReal

namespace ThompsonGroupFUnit
/-- Restriction of `ThompsonGroupFUnit` to order automorphisms of `UnitDyadicRational`. -/
noncomputable def toUnitDyadicOrderIsoHom :
    ThompsonGroupFUnit →* (UnitDyadicRational ≃o UnitDyadicRational) where
  toFun g := (thompsonKappaDyadic.trans
    (ThompsonGroupFReal.toDyadicOrderIsoHom (mulEquivReal g))).trans thompsonKappaDyadic.symm
  map_one' := by ext x; simp
  map_mul' f g := by
    ext x; simp only [map_mul, RelIso.mul_apply, OrderIso.trans_apply, OrderIso.apply_symm_apply]
@[simp, grind =]
theorem val_toUnitDyadicOrderIsoHom_apply (g : ThompsonGroupFUnit) (x : UnitDyadicRational) :
    (toUnitDyadicOrderIsoHom g x).val = (g.val x.toIoo : ℝ) := by
  change (thompsonKappa.symm ((mulEquivReal g : ℝ ≃o ℝ) (thompsonKappa x.toIoo)) : ℝ) = _
  rw [mulEquivReal_apply_coe, OrderIso.trans_apply, OrderIso.trans_apply,
    thompsonKappa.symm_apply_apply, thompsonKappa.symm_apply_apply]
theorem toUnitDyadicOrderIsoHom_injective : Function.Injective toUnitDyadicOrderIsoHom := by
  intro f g h; apply mulEquivReal.injective; apply ThompsonGroupFReal.toDyadicOrderIsoHom_injective
  ext y; have hy := congrArg thompsonKappaDyadic (DFunLike.congr_fun h (thompsonKappaDyadic.symm y))
  simpa [toUnitDyadicOrderIsoHom] using congrArg Subtype.val hy
noncomputable instance instMulActionUnitDyadic :
    MulAction ThompsonGroupFUnit UnitDyadicRational :=
  MulAction.compHom UnitDyadicRational toUnitDyadicOrderIsoHom
@[simp, grind =] theorem val_smul_unitDyadic (g : ThompsonGroupFUnit) (x : UnitDyadicRational) :
    (g • x).val = (g.val x.toIoo : ℝ) := val_toUnitDyadicOrderIsoHom_apply g x
instance instFaithfulSMulUnitDyadic : FaithfulSMul ThompsonGroupFUnit UnitDyadicRational where
  eq_of_smul_eq_smul h := toUnitDyadicOrderIsoHom_injective (RelIso.ext h)
/-- Image of `ThompsonGroupFUnit` inside `UnitDyadicRational ≃o UnitDyadicRational`. -/
noncomputable def unitDyadicSubgroup : Subgroup (UnitDyadicRational ≃o UnitDyadicRational) :=
  toUnitDyadicOrderIsoHom.range
theorem exists_smul_strictMono_eq {n : ℕ} {x y : Fin n → UnitDyadicRational}
    (hx : StrictMono x) (hy : StrictMono y) :
    ∃ g : ThompsonGroupFUnit, ∀ i : Fin n, g • x i = y i := by
  obtain ⟨gR, hgR⟩ := ThompsonGroupFReal.exists_smul_strictMono_eq
    (thompsonKappaDyadic.strictMono.comp hx) (thompsonKappaDyadic.strictMono.comp hy)
  refine ⟨mulEquivReal.symm gR, fun i ↦ ?_⟩
  change toUnitDyadicOrderIsoHom (mulEquivReal.symm gR) (x i) = y i
  simp only [toUnitDyadicOrderIsoHom, MonoidHom.coe_mk, OneHom.coe_mk, OrderIso.trans_apply,
    MulEquiv.apply_symm_apply]
  have hi : ThompsonGroupFReal.toDyadicOrderIsoHom gR (thompsonKappaDyadic (x i)) =
      thompsonKappaDyadic (y i) := hgR i
  rw [hi, thompsonKappaDyadic.symm_apply_apply]
theorem isStronglyTransitive_unitDyadic :
    MulAction.IsStronglyTransitive ThompsonGroupFUnit UnitDyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding
    (fun g ↦ (toUnitDyadicOrderIsoHom g).monotone)).mpr fun _ x y ↦
      exists_smul_strictMono_eq x.strictMono y.strictMono
theorem _root_.UnitDyadicRational.isStronglyTransitive_orderIso :
    MulAction.IsStronglyTransitive
      (UnitDyadicRational ≃o UnitDyadicRational) UnitDyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.monotone)).mpr
    fun _ x y ↦ let ⟨g, hg⟩ := exists_smul_strictMono_eq x.strictMono y.strictMono
      ⟨toUnitDyadicOrderIsoHom g, hg⟩
theorem topologicalClosure_unitDyadicPermSubgroup :
    (unitDyadicSubgroup.map OrderIso.toPermHom).topologicalClosure =
      OrderIso.permSubgroup UnitDyadicRational :=
  OrderIso.topologicalClosure_map_toPermHom_of_isStronglyTransitive
    ((MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.val.monotone)).mpr
      fun _ x y ↦ let ⟨g, hg⟩ := exists_smul_strictMono_eq x.strictMono y.strictMono
        ⟨⟨toUnitDyadicOrderIsoHom g, g, rfl⟩, hg⟩)
end ThompsonGroupFUnit

/-! ### 6. Countable dense non-amenable subgroup of $\mathrm{Aut}(\mathbb{Z}[1/2], \le)$ -/

/-- Piecewise dyadic-linear base map on `[0, 2]` with slopes `4, 1, 1 / 4`. -/
noncomputable def pingPongBasePiece (r : ℝ) : ℝ :=
  if r ≤ 1 / 4 then 4 * r else if r ≤ 1 then r + 3 / 4 else r / 4 + 3 / 2
/-- Explicit piecewise dyadic-linear inverse of `pingPongBasePiece` on `[0, 2]`. -/
noncomputable def pingPongBasePieceInv (s : ℝ) : ℝ :=
  if s ≤ 1 then s / 4 else if s ≤ 7 / 4 then s - 3 / 4 else 4 * s - 6

/-- The $2$-periodic piecewise-affine order automorphism $a_0 \in (\mathbb{R} \simeq_o \mathbb{R})$
for the ping-pong free subgroup. -/
noncomputable def pingPongBaseOrderIso : ℝ ≃o ℝ where
  toFun x := pingPongBasePiece (x - 2 * ⌊x / 2⌋) + 2 * ⌊x / 2⌋
  invFun y := pingPongBasePieceInv (y - 2 * ⌊y / 2⌋) + 2 * ⌊y / 2⌋
  left_inv x := by
    dsimp only; set r := x - 2 * (⌊x / 2⌋ : ℝ)
    have hr : 0 ≤ r ∧ r < 2 :=
      ⟨by linarith [Int.floor_le (x / 2)], by linarith [Int.lt_floor_add_one (x / 2)]⟩
    have hb : 0 ≤ pingPongBasePiece r ∧ pingPongBasePiece r < 2 := by
      dsimp only [pingPongBasePiece]; split_ifs <;> constructor <;> linarith
    have hfl : ⌊(pingPongBasePiece r + 2 * ⌊x / 2⌋) / 2⌋ = ⌊x / 2⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hlinv : pingPongBasePieceInv (pingPongBasePiece r) = r := by
      dsimp only [pingPongBasePiece, pingPongBasePieceInv]; split_ifs <;> linarith
    rw [hfl, add_sub_cancel_right, hlinv, sub_add_cancel]
  right_inv y := by
    dsimp only; set s := y - 2 * (⌊y / 2⌋ : ℝ)
    have hs : 0 ≤ s ∧ s < 2 :=
      ⟨by linarith [Int.floor_le (y / 2)], by linarith [Int.lt_floor_add_one (y / 2)]⟩
    have hb : 0 ≤ pingPongBasePieceInv s ∧ pingPongBasePieceInv s < 2 := by
      dsimp only [pingPongBasePieceInv]; split_ifs <;> constructor <;> linarith
    have hfl : ⌊(pingPongBasePieceInv s + 2 * ⌊y / 2⌋) / 2⌋ = ⌊y / 2⌋ :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hrinv : pingPongBasePiece (pingPongBasePieceInv s) = s := by
      dsimp only [pingPongBasePiece, pingPongBasePieceInv]; split_ifs <;> linarith
    rw [hfl, add_sub_cancel_right, hrinv, sub_add_cancel]
  map_rel_iff' := by
    have hsm : StrictMono
        (fun x : ℝ ↦ pingPongBasePiece (x - 2 * ⌊x / 2⌋) + 2 * ⌊x / 2⌋) := by
      intro x₁ x₂ hx; dsimp only
      have hr10 : 0 ≤ x₁ - 2 * (⌊x₁ / 2⌋ : ℝ) := by linarith [Int.floor_le (x₁ / 2)]
      have hr12 : x₁ - 2 * (⌊x₁ / 2⌋ : ℝ) < 2 := by
        linarith [Int.lt_floor_add_one (x₁ / 2)]
      have hr20 : 0 ≤ x₂ - 2 * (⌊x₂ / 2⌋ : ℝ) := by linarith [Int.floor_le (x₂ / 2)]
      have hr22 : x₂ - 2 * (⌊x₂ / 2⌋ : ℝ) < 2 := by
        linarith [Int.lt_floor_add_one (x₂ / 2)]
      have hb1 : pingPongBasePiece (x₁ - 2 * ⌊x₁ / 2⌋) < 2 := by
        dsimp only [pingPongBasePiece]; split_ifs <;> linarith
      have hb2 : 0 ≤ pingPongBasePiece (x₂ - 2 * ⌊x₂ / 2⌋) := by
        dsimp only [pingPongBasePiece]; split_ifs <;> linarith
      rcases eq_or_lt_of_le (Int.floor_mono (show x₁ / 2 ≤ x₂ / 2 by linarith)) with heq | hlt
      · dsimp only [pingPongBasePiece]; rw [heq]; split_ifs <;> linarith
      · have hq1 : (⌊x₁ / 2⌋ : ℝ) + 1 ≤ ⌊x₂ / 2⌋ := by exact_mod_cast hlt
        linarith
    exact fun {_ _} ↦ hsm.le_iff_le
theorem pingPongBaseOrderIso_add_two_mul (x : ℝ) (m : ℤ) :
    pingPongBaseOrderIso (x + 2 * (m : ℝ)) = pingPongBaseOrderIso x + 2 * (m : ℝ) := by
  change pingPongBasePiece _ + _ = pingPongBasePiece _ + _ + _
  rw [show (x + 2 * (m : ℝ)) / 2 = x / 2 + m by ring, Int.floor_add_intCast]; push_cast
  rw [show x + 2 * (m : ℝ) - 2 * ((⌊x / 2⌋ : ℝ) + m) = x - 2 * ⌊x / 2⌋ by ring]; ring
theorem pingPongBaseOrderIso_symm_add_two_mul (y : ℝ) (m : ℤ) :
    pingPongBaseOrderIso.symm (y + 2 * (m : ℝ)) =
      pingPongBaseOrderIso.symm y + 2 * (m : ℝ) :=
  pingPongBaseOrderIso.injective (by
    rw [pingPongBaseOrderIso.apply_symm_apply, pingPongBaseOrderIso_add_two_mul,
      pingPongBaseOrderIso.apply_symm_apply])
theorem pingPongBaseOrderIso_of_mem_Ico {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    pingPongBaseOrderIso r = pingPongBasePiece r := by
  have hfl : ⌊r / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  change pingPongBasePiece (r - 2 * ⌊r / 2⌋) + 2 * ⌊r / 2⌋ = pingPongBasePiece r
  rw [hfl]; simp
theorem pingPongBaseOrderIso_symm_of_mem_Ico {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) :
    pingPongBaseOrderIso.symm s = pingPongBasePieceInv s := by
  have hfl : ⌊s / 2⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  change pingPongBasePieceInv (s - 2 * ⌊s / 2⌋) + 2 * ⌊s / 2⌋ = pingPongBasePieceInv s
  rw [hfl]; simp
/-- Restriction of `pingPongBaseOrderIso` to `DyadicRational ≃o DyadicRational`. -/
noncomputable def dyadicPingPongBase : DyadicRational ≃o DyadicRational where
  toFun x := ⟨pingPongBaseOrderIso (x : ℝ), by
    change pingPongBasePiece _ + _ ∈ dyadicSubring; dsimp only [pingPongBasePiece]
    have h2q := dyadicSubring.mul_mem (natCast_mem dyadicSubring 2)
      (intCast_mem dyadicSubring ⌊(x : ℝ) / 2⌋)
    have hr := dyadicSubring.sub_mem x.property h2q; refine dyadicSubring.add_mem ?_ h2q; split_ifs
    · exact dyadicSubring.mul_mem (natCast_mem dyadicSubring 4) hr
    · exact dyadicSubring.add_mem hr ⟨3, 2, by norm_num⟩
    · have h2 := div_two_pow_mem_dyadicSubring hr 2; rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
      exact dyadicSubring.add_mem h2 ⟨3, 1, by norm_num⟩⟩
  invFun y := ⟨pingPongBaseOrderIso.symm (y : ℝ), by
    change pingPongBasePieceInv _ + _ ∈ dyadicSubring; dsimp only [pingPongBasePieceInv]
    have h2q := dyadicSubring.mul_mem (natCast_mem dyadicSubring 2)
      (intCast_mem dyadicSubring ⌊(y : ℝ) / 2⌋)
    have hs := dyadicSubring.sub_mem y.property h2q; refine dyadicSubring.add_mem ?_ h2q; split_ifs
    · have h2 := div_two_pow_mem_dyadicSubring hs 2; rwa [show (2 : ℝ) ^ 2 = 4 by norm_num] at h2
    · exact dyadicSubring.sub_mem hs ⟨3, 2, by norm_num⟩
    · exact dyadicSubring.sub_mem (dyadicSubring.mul_mem (natCast_mem dyadicSubring 4) hs)
        (natCast_mem dyadicSubring 6)⟩
  left_inv x := by ext; exact pingPongBaseOrderIso.symm_apply_apply (x : ℝ)
  right_inv y := by ext; exact pingPongBaseOrderIso.apply_symm_apply (y : ℝ)
  map_rel_iff' := pingPongBaseOrderIso.map_rel_iff
@[simp, grind =] theorem val_dyadicPingPongBase_apply (x : DyadicRational) :
    (dyadicPingPongBase x : ℝ) = pingPongBaseOrderIso (x : ℝ) := rfl
@[simp, grind =] theorem val_dyadicPingPongBase_symm_apply (y : DyadicRational) :
    (dyadicPingPongBase.symm y : ℝ) = pingPongBaseOrderIso.symm (y : ℝ) := rfl
/-- Translation `x ↦ x + 1` as an order automorphism of `DyadicRational`. -/
noncomputable def dyadicSigma : DyadicRational ≃o DyadicRational :=
  ThompsonGroupFReal.toDyadicOrderIsoHom ThompsonGroupFReal.sigma
/-- Piecewise-linear generator `τ` as an order automorphism of `DyadicRational`. -/
noncomputable def dyadicTau : DyadicRational ≃o DyadicRational :=
  ThompsonGroupFReal.toDyadicOrderIsoHom ThompsonGroupFReal.tau
@[simp, grind =] theorem val_dyadicSigma_apply (x : DyadicRational) :
    (dyadicSigma x : ℝ) = (x : ℝ) - 1 := rfl
@[simp, grind =] theorem val_dyadicSigma_inv_apply (x : DyadicRational) :
    (dyadicSigma⁻¹ x : ℝ) = (x : ℝ) + 1 := rfl
/-- First ping-pong generator `a₀²` in `DyadicRational ≃o DyadicRational`. -/
noncomputable def dyadicPingPongA : DyadicRational ≃o DyadicRational := dyadicPingPongBase ^ 2
/-- Second ping-pong generator `σ a₀² σ⁻¹` in `DyadicRational ≃o DyadicRational`. -/
noncomputable def dyadicPingPongB : DyadicRational ≃o DyadicRational :=
  dyadicSigma * dyadicPingPongA * dyadicSigma⁻¹
/-- Ping-pong region `⋃ m, (2m - 1/2, 2m + 1/2)` in `DyadicRational` for `a`. -/
def dyadicPingPongSetA : Set DyadicRational :=
  {x | ∃ m : ℤ, 2 * (m : ℝ) - 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 2 * (m : ℝ) + 1 / 2}
/-- Ping-pong region `⋃ m, (2m + 1/2, 2m + 3/2)` in `DyadicRational` for `b`. -/
def dyadicPingPongSetB : Set DyadicRational :=
  {x | ∃ m : ℤ, 2 * (m : ℝ) + 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 2 * (m : ℝ) + 3 / 2}
theorem dyadicPingPongSetA_nonempty : dyadicPingPongSetA.Nonempty :=
  ⟨0, 0, by norm_num, by norm_num⟩
theorem disjoint_dyadicPingPongSet : Disjoint dyadicPingPongSetA dyadicPingPongSetB := by
  rw [Set.disjoint_left]; rintro x ⟨m₁, h1, h2⟩ ⟨m₂, h3, h4⟩
  have hz1 : m₁ < m₂ + 1 := by exact_mod_cast (show (m₁ : ℝ) < (m₂ : ℝ) + 1 by linarith)
  have hz2 : m₂ < m₁ := by exact_mod_cast (show (m₂ : ℝ) < (m₁ : ℝ) by linarith)
  omega
theorem val_dyadicPingPongA_smul (x : DyadicRational) (m : ℤ) :
    ((dyadicPingPongA • x : DyadicRational) : ℝ) =
      pingPongBaseOrderIso (pingPongBaseOrderIso ((x : ℝ) - 2 * (m : ℝ))) + 2 * (m : ℝ) := by
  have hx_eq : (x : ℝ) = ((x : ℝ) - 2 * (m : ℝ)) + 2 * (m : ℝ) := by ring
  rw [dyadicPingPongA, sq, mul_smul]
  change pingPongBaseOrderIso (pingPongBaseOrderIso (x : ℝ)) = _; conv_lhs => rw [hx_eq]
  rw [pingPongBaseOrderIso_add_two_mul, pingPongBaseOrderIso_add_two_mul]
theorem val_dyadicPingPongA_inv_smul (x : DyadicRational) (m : ℤ) :
    ((dyadicPingPongA⁻¹ • x : DyadicRational) : ℝ) =
      pingPongBaseOrderIso.symm (pingPongBaseOrderIso.symm ((x : ℝ) - 2 * (m : ℝ))) +
        2 * (m : ℝ) := by
  have hx_eq : (x : ℝ) = ((x : ℝ) - 2 * (m : ℝ)) + 2 * (m : ℝ) := by ring
  rw [show dyadicPingPongA⁻¹ = dyadicPingPongBase⁻¹ * dyadicPingPongBase⁻¹ by
    dsimp only [dyadicPingPongA]; group, mul_smul]
  change pingPongBaseOrderIso.symm (pingPongBaseOrderIso.symm (x : ℝ)) = _; conv_lhs => rw [hx_eq]
  rw [pingPongBaseOrderIso_symm_add_two_mul, pingPongBaseOrderIso_symm_add_two_mul]
theorem dyadicPingPongA_pow_smul_subset (k : ℕ) (hk : 1 ≤ k) :
    dyadicPingPongA ^ k • dyadicPingPongSetB ⊆
      {x : DyadicRational |
        ∃ m : ℤ, 2 * (m : ℝ) - 1 / 2 < (x : ℝ) ∧ (x : ℝ) < 2 * (m : ℝ)} := by
  induction k, hk using Nat.le_induction with
  | base =>
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩; rw [pow_one]; set z : ℝ := (x : ℝ) - 2 * (m : ℝ)
    have hw : 5 / 4 < pingPongBaseOrderIso z ∧ pingPongBaseOrderIso z < 15 / 8 := by
      rw [pingPongBaseOrderIso_of_mem_Ico (by dsimp only [z]; linarith)
        (by dsimp only [z]; linarith)]
      dsimp only [pingPongBasePiece]; split_ifs <;> constructor <;> dsimp only [z] at * <;> linarith
    have ha2 : pingPongBaseOrderIso (pingPongBaseOrderIso z) =
        pingPongBaseOrderIso z / 4 + 3 / 2 := by
      rw [pingPongBaseOrderIso_of_mem_Ico (by linarith [hw.1]) (by linarith [hw.2])]
      dsimp only [pingPongBasePiece]; split_ifs <;> linarith [hw.1]
    refine ⟨m + 1, ?_, ?_⟩ <;>
      (rw [val_dyadicPingPongA_smul x m, ha2]; push_cast; linarith [hw.1, hw.2])
  | succ _ _ ih =>
    rw [pow_succ', mul_smul]; refine (Set.smul_set_mono ih).trans ?_
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩; set z : ℝ := (x : ℝ) - 2 * ((m - 1 : ℤ) : ℝ)
    have hz1 : 3 / 2 < z := by dsimp only [z]; push_cast; linarith
    have hz2 : z < 2 := by dsimp only [z]; push_cast; linarith
    have ha1 : pingPongBaseOrderIso z = z / 4 + 3 / 2 := by
      rw [pingPongBaseOrderIso_of_mem_Ico (by linarith) hz2]
      dsimp only [pingPongBasePiece]; split_ifs <;> linarith
    have ha2 : pingPongBaseOrderIso (pingPongBaseOrderIso z) =
        pingPongBaseOrderIso z / 4 + 3 / 2 := by
      rw [pingPongBaseOrderIso_of_mem_Ico (by linarith [ha1]) (by linarith [ha1])]
      dsimp only [pingPongBasePiece]; split_ifs <;> linarith [ha1]
    refine ⟨m, ?_, ?_⟩ <;>
      (rw [val_dyadicPingPongA_smul x (m - 1), ha2, ha1]; dsimp only [z]; push_cast; linarith)
theorem dyadicPingPongA_inv_pow_smul_subset (k : ℕ) (hk : 1 ≤ k) :
    (dyadicPingPongA⁻¹) ^ k • dyadicPingPongSetB ⊆
      {x : DyadicRational |
        ∃ m : ℤ, 2 * (m : ℝ) < (x : ℝ) ∧ (x : ℝ) < 2 * (m : ℝ) + 1 / 2} := by
  induction k, hk using Nat.le_induction with
  | base =>
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩; rw [pow_one]; set z : ℝ := (x : ℝ) - 2 * (m : ℝ)
    have hw : 1 / 8 < pingPongBaseOrderIso.symm z ∧ pingPongBaseOrderIso.symm z < 3 / 4 := by
      rw [pingPongBaseOrderIso_symm_of_mem_Ico (by dsimp only [z]; linarith)
        (by dsimp only [z]; linarith)]
      dsimp only [pingPongBasePieceInv]
      split_ifs <;> constructor <;> dsimp only [z] at * <;> linarith
    have ha2 : pingPongBaseOrderIso.symm (pingPongBaseOrderIso.symm z) =
        pingPongBaseOrderIso.symm z / 4 := by
      rw [pingPongBaseOrderIso_symm_of_mem_Ico (by linarith [hw.1]) (by linarith [hw.2])]
      dsimp only [pingPongBasePieceInv]; split_ifs <;> linarith [hw.2]
    refine ⟨m, ?_, ?_⟩ <;> (rw [val_dyadicPingPongA_inv_smul x m, ha2]; linarith [hw.1, hw.2])
  | succ _ _ ih =>
    rw [pow_succ', mul_smul]; refine (Set.smul_set_mono ih).trans ?_
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩; set z : ℝ := (x : ℝ) - 2 * (m : ℝ)
    have hz1 : 0 < z := by dsimp only [z]; linarith
    have hz2 : z < 1 / 2 := by dsimp only [z]; linarith
    have ha1 : pingPongBaseOrderIso.symm z = z / 4 := by
      rw [pingPongBaseOrderIso_symm_of_mem_Ico hz1.le (by linarith)]
      dsimp only [pingPongBasePieceInv]; split_ifs <;> linarith
    have ha2 : pingPongBaseOrderIso.symm (pingPongBaseOrderIso.symm z) =
        pingPongBaseOrderIso.symm z / 4 := by
      rw [pingPongBaseOrderIso_symm_of_mem_Ico (by linarith [ha1]) (by linarith [ha1])]
      dsimp only [pingPongBasePieceInv]; split_ifs <;> linarith [ha1]
    refine ⟨m, ?_, ?_⟩ <;>
      (rw [val_dyadicPingPongA_inv_smul x m, ha2, ha1]; dsimp only [z]; linarith)
theorem dyadicPingPongA_zpow_smul_subset {n : ℤ} (hn : n ≠ 0) :
    dyadicPingPongA ^ n • dyadicPingPongSetB ⊆ dyadicPingPongSetA := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · lift -n to ℕ using (by omega) with k hk
    rw [show n = -(k : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
    exact (dyadicPingPongA_inv_pow_smul_subset k (by omega)).trans
      fun _ ⟨m, h1, h2⟩ ↦ ⟨m, by linarith, h2⟩
  · exact absurd rfl hn
  · lift n to ℕ using hpos.le; rw [zpow_natCast]
    exact (dyadicPingPongA_pow_smul_subset n (by omega)).trans
      fun _ ⟨m, h1, h2⟩ ↦ ⟨m, h1, by linarith⟩
theorem dyadicPingPongB_zpow_smul_subset {n : ℤ} (hn : n ≠ 0) :
    dyadicPingPongB ^ n • dyadicPingPongSetA ⊆ dyadicPingPongSetB := by
  rw [show dyadicPingPongB ^ n = dyadicSigma * dyadicPingPongA ^ n * dyadicSigma⁻¹ by
    simp [dyadicPingPongB], mul_smul, mul_smul]
  have h1 : dyadicSigma⁻¹ • dyadicPingPongSetA ⊆ dyadicPingPongSetB := by
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩
    exact ⟨m, by simpa [RelIso.smul_def] using show _ < (x : ℝ) + 1 by linarith,
      by simpa [RelIso.smul_def] using show (x : ℝ) + 1 < _ by linarith⟩
  have h2 : dyadicSigma • dyadicPingPongSetA ⊆ dyadicPingPongSetB := by
    rintro _ ⟨x, ⟨m, hm1, hm2⟩, rfl⟩
    exact ⟨m - 1, by simpa [RelIso.smul_def] using
        show 2 * ((m - 1 : ℤ) : ℝ) + 1 / 2 < (x : ℝ) - 1 by push_cast; linarith,
      by simpa [RelIso.smul_def] using
        show (x : ℝ) - 1 < 2 * ((m - 1 : ℤ) : ℝ) + 3 / 2 by push_cast; linarith⟩
  exact (Set.smul_set_mono ((Set.smul_set_mono h1).trans
    (dyadicPingPongA_zpow_smul_subset hn))).trans h2
theorem injective_lift_dyadicPingPong :
    Function.Injective (FreeGroup.lift ![dyadicPingPongA, dyadicPingPongB]) :=
  FreeGroup.injective_lift_of_ping_pong_pair dyadicPingPongSetA_nonempty disjoint_dyadicPingPongSet
    (fun _ hn ↦ dyadicPingPongA_zpow_smul_subset hn)
    (fun _ hn ↦ dyadicPingPongB_zpow_smul_subset hn)
/-- Finitely generated countable subgroup $H = \langle \bar{\sigma}, \bar{\tau}, a, b \rangle \le
(\mathrm{DyadicRational} \simeq_o \mathrm{DyadicRational})$, dense for pointwise convergence and
non-amenable in the discrete topology. -/
noncomputable def dyadicDenseFreeSubgroup : Subgroup (DyadicRational ≃o DyadicRational) :=
  Subgroup.closure {dyadicSigma, dyadicTau, dyadicPingPongA, dyadicPingPongB}
namespace dyadicDenseFreeSubgroup
/-- Translation generator `σ` inside `dyadicDenseFreeSubgroup`. -/
noncomputable def sigma : dyadicDenseFreeSubgroup :=
  ⟨dyadicSigma, Subgroup.subset_closure (by simp)⟩
/-- Piecewise-linear generator `τ` inside `dyadicDenseFreeSubgroup`. -/
noncomputable def tau : dyadicDenseFreeSubgroup :=
  ⟨dyadicTau, Subgroup.subset_closure (by simp)⟩
/-- First ping-pong generator `a` inside `dyadicDenseFreeSubgroup`. -/
noncomputable def genA : dyadicDenseFreeSubgroup :=
  ⟨dyadicPingPongA, Subgroup.subset_closure (by simp)⟩
/-- Second ping-pong generator `b` inside `dyadicDenseFreeSubgroup`. -/
noncomputable def genB : dyadicDenseFreeSubgroup :=
  ⟨dyadicPingPongB, Subgroup.subset_closure (by simp)⟩
theorem closure_generators_eq_top :
    Subgroup.closure ({sigma, tau, genA, genB} : Set dyadicDenseFreeSubgroup) = ⊤ :=
  Subgroup.closure_eq_top_of_subtype_image rfl (by ext; simp [sigma, tau, genA, genB])
instance instFG : Group.FG dyadicDenseFreeSubgroup :=
  Group.fg_iff.mpr ⟨{sigma, tau, genA, genB}, closure_generators_eq_top, by simp⟩
instance instCountable : Countable dyadicDenseFreeSubgroup := by
  refine countable_of_surjective_freeGroup (α := Fin 4) ![sigma, tau, genA, genB] ?_
  rw [show Set.range (![sigma, tau, genA, genB] : Fin 4 → dyadicDenseFreeSubgroup) =
    {sigma, tau, genA, genB} by
      ext; exact ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp,
        by rintro (rfl | rfl | rfl | rfl)
           exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩,
    closure_generators_eq_top]
instance instTopologicalSpace : TopologicalSpace dyadicDenseFreeSubgroup := ⊥
instance instDiscreteTopology : DiscreteTopology dyadicDenseFreeSubgroup := ⟨rfl⟩

theorem thompsonFDyadicSubgroup_le :
    ThompsonGroupFReal.dyadicSubgroup ≤ dyadicDenseFreeSubgroup := by
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  exact Subgroup.closure_induction (p := fun g hg ↦
      ThompsonGroupFReal.toDyadicOrderIsoHom ⟨g, hg⟩ ∈ dyadicDenseFreeSubgroup)
    (by rintro g (rfl | rfl) <;>
      [exact Subgroup.subset_closure (by simp [dyadicSigma, ThompsonGroupFReal.sigma]);
       exact Subgroup.subset_closure (by simp [dyadicTau, ThompsonGroupFReal.tau])])
    dyadicDenseFreeSubgroup.one_mem
    (fun _ _ _ _ h₁ h₂ ↦ dyadicDenseFreeSubgroup.mul_mem h₁ h₂)
    (fun _ _ h ↦ dyadicDenseFreeSubgroup.inv_mem h) hg

theorem isStronglyTransitive :
    MulAction.IsStronglyTransitive dyadicDenseFreeSubgroup DyadicRational :=
  (MulAction.isStronglyTransitive_iff_forall_orderEmbedding (fun g ↦ g.val.monotone)).mpr
    fun _ x y ↦
      let ⟨g, hg⟩ := ThompsonGroupFReal.exists_smul_strictMono_eq x.strictMono y.strictMono
      ⟨⟨ThompsonGroupFReal.toDyadicOrderIsoHom g,
        thompsonFDyadicSubgroup_le ⟨g, rfl⟩⟩, hg⟩

theorem topologicalClosure_map_toPermHom :
    (dyadicDenseFreeSubgroup.map OrderIso.toPermHom).topologicalClosure =
      OrderIso.permSubgroup DyadicRational :=
  OrderIso.topologicalClosure_map_toPermHom_of_isStronglyTransitive isStronglyTransitive

theorem denseRange_subgroupToPermSubgroupHom :
    DenseRange (OrderIso.subgroupToPermSubgroupHom dyadicDenseFreeSubgroup) :=
  OrderIso.denseRange_subgroupToPermSubgroupHom_of_isStronglyTransitive isStronglyTransitive

/-- Injective homomorphism `FreeGroup (Fin 2) →* dyadicDenseFreeSubgroup` via `genA, genB`. -/
noncomputable def freeGroupLift : FreeGroup (Fin 2) →* dyadicDenseFreeSubgroup :=
  FreeGroup.lift ![genA, genB]
@[simp, grind =] theorem freeGroupLift_of_zero :
    freeGroupLift (FreeGroup.of (0 : Fin 2)) = genA := by simp [freeGroupLift]
@[simp, grind =] theorem freeGroupLift_of_one :
    freeGroupLift (FreeGroup.of (1 : Fin 2)) = genB := by simp [freeGroupLift]

theorem freeGroupLift_injective : Function.Injective freeGroupLift := by
  intro w₁ w₂ hw
  have hhom : dyadicDenseFreeSubgroup.subtype.comp freeGroupLift =
      FreeGroup.lift ![dyadicPingPongA, dyadicPingPongB] := by ext i; fin_cases i <;> rfl
  exact injective_lift_dyadicPingPong
    (by simpa [← hhom] using congrArg dyadicDenseFreeSubgroup.subtype hw)

theorem not_amenable_of_discrete {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (φ : dyadicDenseFreeSubgroup →* G) (hφ : Function.Injective φ) : ¬ TauCeti.Amenable G :=
  TauCeti.not_amenable_of_injective_freeGroup (φ.comp freeGroupLift)
    (hφ.comp freeGroupLift_injective)

theorem not_amenable_discrete : ¬ TauCeti.Amenable dyadicDenseFreeSubgroup :=
  TauCeti.not_amenable_of_injective_freeGroup freeGroupLift freeGroupLift_injective

end dyadicDenseFreeSubgroup
