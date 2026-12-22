module

public import PaperLib.Topology.Category.InverseLimit
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.QuotientTower

/-!
# Sequential Inverse Limits of Topological and Profinite Groups

Countable inverse sequences of groups $T = (G_n, f_n)_{n \in \mathbb{N}}$
(`ProfiniteGrp.InverseGroupSeq`), iterated bonding homomorphisms $f_{n,m} \colon G_m \to^* G_n$
($n \le m$), and sequential inverse limits $\varprojlim T$ (`ProfiniteGrp.InverseGroupSeq.Limit`)
built canonically on `Topology.InverseSeq` and `Topology.InverseLimit`. Covers the limit group,
projections, universal cone lifts, kernel filtration, topological and profinite properties,
`TauCeti.FiniteQuotientTower` bridge, closed-subgroup approximation, shifted kernel sequences
`T.shiftKernelSeq j` (`T.kerSubgroup j ≃ₜ* (T.shiftKernelSeq j).Limit`), and witnesses.

## Main declarations

* `ProfiniteGrp.InverseGroupSeq`, `ProfiniteGrp.InverseGroupSeq.const`,
  `ProfiniteGrp.InverseGroupSeq.toInverseSeq`, `ProfiniteGrp.InverseGroupSeq.bondingHom`,
  `ProfiniteGrp.InverseGroupSeq.surjective_bondingHom`: inverse group sequences and bonding maps.
* `ProfiniteGrp.InverseGroupSeq.Limit`, `ProfiniteGrp.InverseGroupSeq.proj`,
  `ProfiniteGrp.InverseGroupSeq.proj_surjective`, `ProfiniteGrp.InverseGroupSeq.liftHom`,
  `ProfiniteGrp.InverseGroupSeq.liftHom_unique`, `ProfiniteGrp.InverseGroupSeq.ker_liftHom`,
  `ProfiniteGrp.InverseGroupSeq.liftHom_injective_iff`,
  `ProfiniteGrp.InverseGroupSeq.liftHom_injective`: limit group and universal property.
* `ProfiniteGrp.InverseGroupSeq.kerSubgroup`, `ProfiniteGrp.InverseGroupSeq.kerSubgroup_antitone`,
  `ProfiniteGrp.InverseGroupSeq.iInf_kerSubgroup_eq_bot`,
  `ProfiniteGrp.InverseGroupSeq.map_proj_ne_bot_iff`,
  `ProfiniteGrp.InverseGroupSeq.kerSubgroup_strictAnti_of_ker_ne_bot`,
  `ProfiniteGrp.InverseGroupSeq.infinite_limit_of_surjective_of_ker_ne_bot`: kernel filtration.
* `ProfiniteGrp.InverseGroupSeq.instTopologicalSpaceLimit`,
  `ProfiniteGrp.InverseGroupSeq.instIsTopologicalGroupLimit`,
  `ProfiniteGrp.InverseGroupSeq.continuous_proj`,
  `ProfiniteGrp.InverseGroupSeq.continuous_liftHom_iff`,
  `ProfiniteGrp.InverseGroupSeq.instT2SpaceLimit`,
  `ProfiniteGrp.InverseGroupSeq.instTotallyDisconnectedSpaceLimit`,
  `ProfiniteGrp.InverseGroupSeq.compactSpace_of_compact_t2`,
  `ProfiniteGrp.InverseGroupSeq.openNormalSubgroup`,
  `ProfiniteGrp.InverseGroupSeq.toFiniteQuotientTower`,
  `ProfiniteGrp.InverseGroupSeq.iInf_sup_kerSubgroup_eq_of_isClosed`,
  `ProfiniteGrp.InverseGroupSeq.mem_of_isClosed_iff_forall_proj_mem`: profinite topology & tower.
* `ProfiniteGrp.InverseGroupSeq.shiftKernelSubgroup`,
  `ProfiniteGrp.InverseGroupSeq.shiftKernelSubgroup_eq_ker_bondingHom`,
  `ProfiniteGrp.InverseGroupSeq.shiftKernelSeq`,
  `ProfiniteGrp.InverseGroupSeq.kerContinuousMulEquiv`: shifted kernel sequence and `≃ₜ*`.
* `ProfiniteGrp.InverseGroupSeq.twoAdicSeq`,
  `ProfiniteGrp.InverseGroupSeq.nontrivial_limit_const_zmodTwo`,
  `ProfiniteGrp.InverseGroupSeq.twoAdicSeq_profinite_and_infinite`,
  `ProfiniteGrp.InverseGroupSeq.trivialBondZModTwoSeq`,
  `ProfiniteGrp.InverseGroupSeq.not_surjective_proj_trivialBondZModTwoSeq`: witnesses.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

universe u v

namespace ProfiniteGrp

/-! ### 1. Inverse Group Sequences and Iterated Bonding Homomorphisms -/

/-- A countable inverse sequence $T = (G_n, f_n)_{n \in \mathbb{N}}$ of groups in `Type u`,
consisting of level groups $G_n$ and single-step bonding homomorphisms
$f_n \colon G_{n+1} \to^* G_n$. -/
structure InverseGroupSeq : Type (u + 1) where
  /-- The level group $G_n$ at index $n \in \mathbb{N}$. -/
  obj : ℕ → Type u
  /-- The group instance on each level $G_n$. -/
  [instGroup : ∀ n, Group (obj n)]
  /-- The single-step bonding homomorphism $f_n \colon G_{n+1} \to^* G_n$. -/
  bond : ∀ n : ℕ, obj (n + 1) →* obj n

attribute [instance] InverseGroupSeq.instGroup

namespace InverseGroupSeq

section BondingHom

/-- The constant inverse group sequence $(G, \mathrm{id}_G)_{n \in \mathbb{N}}$ associated to a
group `G`. -/
abbrev const (G : Type u) [Group G] : InverseGroupSeq.{u} where
  obj _ := G
  bond _ := MonoidHom.id G

/-- `ProfiniteGrp.InverseGroupSeq` is nontrivial in every universe `u`, witnessed by the identity
and trivial bonding homomorphisms on `ULift.{u} (Multiplicative (ZMod 2))`. -/
instance instNontrivial : Nontrivial InverseGroupSeq.{u} := by
  let G := ULift.{u} (Multiplicative (ZMod 2))
  refine ⟨⟨fun _ ↦ G, fun _ ↦ MonoidHom.id G⟩, ⟨fun _ ↦ G, fun _ ↦ 1⟩, fun h ↦ ?_⟩
  have hbond : HEq (InverseGroupSeq.mk (fun _ ↦ G) fun _ ↦ MonoidHom.id G).bond
      (InverseGroupSeq.mk (fun _ ↦ G) fun _ ↦ 1).bond := h ▸ HEq.rfl
  have hval := congrArg (Multiplicative.toAdd ∘ ULift.down)
    (DFunLike.congr_fun (congrFun (eq_of_heq hbond) 0)
      (⟨Multiplicative.ofAdd (1 : ZMod 2)⟩ : G))
  exact (by decide : (1 : ZMod 2) ≠ 0) hval

/-- The underlying set-level inverse sequence `Topology.InverseSeq` of an `InverseGroupSeq`. -/
abbrev toInverseSeq (T : InverseGroupSeq.{u}) : Topology.InverseSeq.{u} where
  obj := T.obj
  bond n x := T.bond n x

/-- Definitional unfolding of `ProfiniteGrp.InverseGroupSeq.toInverseSeq`. -/
lemma toInverseSeq_def (T : InverseGroupSeq.{u}) :
    T.toInverseSeq = { obj := T.obj, bond := fun n x ↦ T.bond n x } := rfl

lemma toInverseSeq_obj (T : InverseGroupSeq.{u}) (n : ℕ) : T.toInverseSeq.obj n = T.obj n := rfl

lemma toInverseSeq_bond (T : InverseGroupSeq.{u}) (n : ℕ) (x : T.obj (n + 1)) :
    T.toInverseSeq.bond n x = T.bond n x := rfl

/-- The iterated multi-step bonding homomorphism $f_{n,m} \colon G_m \to^* G_n$ for $n \le m$,
wrapping `(T.toInverseSeq).bondingMap n m h`. -/
def bondingHom (T : InverseGroupSeq.{u}) (n m : ℕ) (h : n ≤ m) : T.obj m →* T.obj n where
  toFun := T.toInverseSeq.bondingMap n m h
  map_one' := by
    induction h with
    | refl => rw [Topology.InverseSeq.bondingMap_self]; rfl
    | @step k hnk ih =>
      rw [Topology.InverseSeq.bondingMap_succ_right T.toInverseSeq hnk, toInverseSeq_bond,
        map_one, ih]
  map_mul' x y := by
    induction h with
    | refl => rw [Topology.InverseSeq.bondingMap_self]; rfl
    | @step k hnk ih =>
      have hs := Topology.InverseSeq.bondingMap_succ_right T.toInverseSeq hnk
      rw [hs (x * y), hs x, hs y, toInverseSeq_bond, toInverseSeq_bond, toInverseSeq_bond,
        map_mul, ih]

/-- Definitional unfolding of the underlying map of `ProfiniteGrp.InverseGroupSeq.bondingHom`. -/
lemma bondingHom_def (T : InverseGroupSeq.{u}) (n m : ℕ) (h : n ≤ m) :
    (T.bondingHom n m h : T.obj m → T.obj n) = T.toInverseSeq.bondingMap n m h := rfl

@[simp, grind =]
lemma bondingHom_apply (T : InverseGroupSeq.{u}) (n m : ℕ) (h : n ≤ m) (x : T.obj m) :
    T.bondingHom n m h x = T.toInverseSeq.bondingMap n m h x := rfl

/-- At equal indices $n = m$, `T.bondingHom n n` is the identity homomorphism on `T.obj n`. -/
@[simp]
lemma bondingHom_self (T : InverseGroupSeq.{u}) (n : ℕ) :
    T.bondingHom n n (le_refl n) = MonoidHom.id (T.obj n) := by ext x; simp

lemma bondingHom_self_apply (T : InverseGroupSeq.{u}) {n : ℕ} (h : n ≤ n) (x : T.obj n) :
    T.bondingHom n n h x = x := by simp

/-- Right-step recurrence $f_{n,m+1}(x) = f_{n,m}(f_m(x))$ for $n \le m$. -/
lemma bondingHom_succ_right (T : InverseGroupSeq.{u}) {n m : ℕ} (h : n ≤ m) (x : T.obj (m + 1)) :
    T.bondingHom n (m + 1) (Nat.le_succ_of_le h) x = T.bondingHom n m h (T.bond m x) :=
  T.toInverseSeq.bondingMap_succ_right h x

/-- Single-step specialization $f_{n,n+1}(x) = f_n(x)$. -/
lemma bondingHom_succ (T : InverseGroupSeq.{u}) (n : ℕ) (x : T.obj (n + 1)) :
    T.bondingHom n (n + 1) (Nat.le_succ n) x = T.bond n x :=
  T.toInverseSeq.bondingMap_succ n x

/-- Contravariant composition law $f_{n,k}(f_{k,m}(x)) = f_{n,m}(x)$ for $n \le k \le m$. -/
lemma bondingHom_comp (T : InverseGroupSeq.{u}) {n k m : ℕ} (h₁ : n ≤ k) (h₂ : k ≤ m)
    (x : T.obj m) :
    T.bondingHom n k h₁ (T.bondingHom k m h₂ x) = T.bondingHom n m (le_trans h₁ h₂) x := by simp

/-- Composition of multi-step bonding homomorphisms as bundled group homomorphisms. -/
@[simp]
lemma bondingHom_comp_bondingHom (T : InverseGroupSeq.{u}) {n k m : ℕ} (h₁ : n ≤ k)
    (h₂ : k ≤ m) :
    (T.bondingHom n k h₁).comp (T.bondingHom k m h₂) = T.bondingHom n m (le_trans h₁ h₂) :=
  MonoidHom.ext fun x ↦ T.bondingHom_comp h₁ h₂ x

/-- Left-step recurrence $f_n(f_{n+1,m}(x)) = f_{n,m}(x)$ for $n + 1 \le m$. -/
lemma bondingHom_succ_left (T : InverseGroupSeq.{u}) {n m : ℕ} (h : n + 1 ≤ m) (x : T.obj m) :
    T.bond n (T.bondingHom (n + 1) m h x) = T.bondingHom n m (Nat.le_of_succ_le h) x :=
  T.toInverseSeq.bondingMap_succ_left h x

/-- If every single-step bonding homomorphism `T.bond k` is surjective, then every multi-step
bonding homomorphism `T.bondingHom n m h` ($n \le m$) is surjective. -/
theorem surjective_bondingHom {T : InverseGroupSeq.{u}}
    (hsurj : ∀ k, Function.Surjective (T.bond k)) {n m : ℕ} (h : n ≤ m) :
    Function.Surjective (T.bondingHom n m h) := by
  induction h with
  | refl => simpa [bondingHom_self] using Function.surjective_id
  | @step k hnk ih =>
    intro y; obtain ⟨z, rfl⟩ := ih y; obtain ⟨w, rfl⟩ := hsurj k z
    exact ⟨w, T.bondingHom_succ_right hnk w⟩

end BondingHom

/-! ### 2. Sequential Inverse Limit Group, Projections, Lifts, and Kernel Filtration -/

/-- The sequential inverse limit $\varprojlim T$ of an inverse group sequence `T`, realized on
`Topology.InverseLimit T.toInverseSeq`. -/
def Limit (T : InverseGroupSeq.{u}) : Type u := Topology.InverseLimit T.toInverseSeq

/-- Definitional unfolding of `ProfiniteGrp.InverseGroupSeq.Limit`. -/
lemma limit_def (T : InverseGroupSeq.{u}) : T.Limit = Topology.InverseLimit T.toInverseSeq := rfl

namespace Limit

variable {T : InverseGroupSeq.{u}}

/-- Underlying coordinate map `T.Limit → ∀ n, T.obj n`. -/
def toPi (x : T.Limit) (n : ℕ) : T.obj n := Topology.InverseLimit.proj T.toInverseSeq n x

/-- Coercion from `T.Limit` to the coordinate product $\prod_{n \in \mathbb{N}} G_n$. -/
instance instCoeFun : CoeFun T.Limit (fun _ ↦ ∀ n : ℕ, T.obj n) := ⟨toPi⟩

/-- Two coherent threads in `T.Limit` are equal if and only if all of their coordinates are
equal. -/
@[ext]
lemma ext {x y : T.Limit} (h : ∀ n : ℕ, x n = y n) : x = y :=
  Topology.InverseLimit.ext (C := T.toInverseSeq) h

/-- Construct an element of `T.Limit` from a coherent family of coordinates. -/
def mk (x : ∀ n : ℕ, T.obj n) (hx : ∀ n : ℕ, T.bond n (x (n + 1)) = x n) : T.Limit := ⟨x, hx⟩

@[simp]
lemma mk_apply (x : ∀ n : ℕ, T.obj n) (hx : ∀ n : ℕ, T.bond n (x (n + 1)) = x n) (n : ℕ) :
    mk x hx n = x n := rfl

/-- Single-step coherence $f_n(x_{n+1}) = x_n$ for $x \in \varprojlim T$. -/
lemma bond_proj (x : T.Limit) (n : ℕ) : T.bond n (x (n + 1)) = x n :=
  Topology.InverseLimit.bond_proj (C := T.toInverseSeq) x n

/-- Multi-step coherence $f_{n,m}(x_m) = x_n$ for $x \in \varprojlim T$ and $n \le m$. -/
lemma bondingHom_proj (x : T.Limit) {n m : ℕ} (h : n ≤ m) : T.bondingHom n m h (x m) = x n :=
  Topology.InverseLimit.bondingMap_proj (C := T.toInverseSeq) x h

/-- Pointwise group structure on `T.Limit` inherited from the level groups `T.obj n`. -/
instance instGroup : Group T.Limit where
  one := ⟨fun _ ↦ 1, fun n ↦ by rw [toInverseSeq_bond, map_one]⟩
  mul x y := ⟨fun n ↦ x n * y n, fun n ↦ by
    rw [toInverseSeq_bond, map_mul, bond_proj x n, bond_proj y n]⟩
  inv x := ⟨fun n ↦ (x n)⁻¹, fun n ↦ by rw [toInverseSeq_bond, map_inv, bond_proj x n]⟩
  mul_assoc _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext fun _ ↦ one_mul _
  mul_one _ := ext fun _ ↦ mul_one _
  inv_mul_cancel _ := ext fun _ ↦ inv_mul_cancel _

@[simp] lemma coe_one : ((1 : T.Limit) : ∀ n : ℕ, T.obj n) = 1 := rfl

@[simp] lemma coe_mul (x y : T.Limit) : ((x * y : T.Limit) : ∀ n : ℕ, T.obj n) = ⇑x * ⇑y := rfl

@[simp] lemma coe_inv (x : T.Limit) : ((x⁻¹ : T.Limit) : ∀ n : ℕ, T.obj n) = (⇑x)⁻¹ := rfl

@[simp] lemma one_apply (n : ℕ) : (1 : T.Limit) n = 1 := rfl

@[simp] lemma mul_apply (x y : T.Limit) (n : ℕ) : (x * y) n = x n * y n := rfl

@[simp] lemma inv_apply (x : T.Limit) (n : ℕ) : x⁻¹ n = (x n)⁻¹ := rfl

end Limit

section ProjectionsAndLifts

variable (T : InverseGroupSeq.{u}) in
/-- The $n$-th coordinate projection homomorphism `T.Limit →* T.obj n`. -/
def proj (n : ℕ) : T.Limit →* T.obj n where
  toFun x := x n
  map_one' := rfl
  map_mul' _ _ := rfl

variable (T : InverseGroupSeq.{u}) in
/-- Definitional unfolding of the underlying map of `ProfiniteGrp.InverseGroupSeq.proj`. -/
lemma proj_def (n : ℕ) : (T.proj n : T.Limit → T.obj n) = fun x ↦ x n := rfl

@[simp, grind =]
lemma proj_apply {T : InverseGroupSeq.{u}} (n : ℕ) (x : T.Limit) : T.proj n x = x n := rfl

/-- Single-step compatibility `(T.bond n).comp (T.proj (n + 1)) = T.proj n`. -/
@[simp]
lemma bond_comp_proj {T : InverseGroupSeq.{u}} (n : ℕ) :
    (T.bond n).comp (T.proj (n + 1)) = T.proj n :=
  MonoidHom.ext fun x ↦ Limit.bond_proj x n

/-- Multi-step compatibility `(T.bondingHom n m h).comp (T.proj m) = T.proj n` for $n \le m$. -/
@[simp]
lemma bondingHom_comp_proj {T : InverseGroupSeq.{u}} {n m : ℕ} (h : n ≤ m) :
    (T.bondingHom n m h).comp (T.proj m) = T.proj n :=
  MonoidHom.ext fun x ↦ Limit.bondingHom_proj x h

/-- If every single-step bonding homomorphism `T.bond k` is surjective, then every coordinate
projection `T.proj n : T.Limit →* T.obj n` is surjective. -/
theorem proj_surjective {T : InverseGroupSeq.{u}}
    (hsurj : ∀ k, Function.Surjective (T.bond k)) (n : ℕ) :
    Function.Surjective (T.proj n) := by
  classical
  intro y
  let step : ∀ m, T.obj (n + m) → T.obj (n + (m + 1)) := fun _ z ↦ Classical.choose (hsurj _ z)
  have hstep : ∀ m z, T.bond (n + m) (step m z) = z := fun _ z ↦ Classical.choose_spec (hsurj _ z)
  let up : ∀ m, T.obj (n + m) := Nat.rec y step
  have hup : ∀ {a b k : ℕ}, a = b → ∀ (ha : n + a = k) (hb : n + b = k),
      ha ▸ up a = hb ▸ up b := by intro a b _ h _ _; subst h; rfl
  have hbc : ∀ {k m : ℕ} (h₁ : n + (m + 1) = k + 1) (h₂ : n + m = k)
      (z : T.obj (n + (m + 1))), T.bond k (h₁ ▸ z) = h₂ ▸ T.bond (n + m) z := by
    intro k m h₁ h₂ z; cases h₂; rfl
  let x : ∀ k, T.obj k := fun k ↦
    if hkn : k < n then T.bondingHom k n hkn.le y else (by omega : n + (k - n) = k) ▸ up (k - n)
  have hx : ∀ k, T.bond k (x (k + 1)) = x k := fun k ↦ by
    dsimp only [x]
    split_ifs with hk1 hk
    · exact T.bondingHom_succ_left hk1.le y
    · exact (hk (Nat.lt_of_succ_lt hk1)).elim
    · have hsub : k + 1 - n = 0 := by omega
      have hkn : k + 1 = n := by omega
      subst hkn
      rw [hup hsub _ rfl, T.bondingHom_succ k y]; rfl
    · rw [hup (by omega : k + 1 - n = (k - n) + 1) _ (by omega),
        hbc (by omega) (by omega) (up ((k - n) + 1)), hstep (k - n) (up (k - n))]
  refine ⟨Limit.mk x hx, ?_⟩
  rw [proj_apply, Limit.mk_apply]; dsimp only [x]
  split_ifs with hn
  · exact (lt_irrefl n hn).elim
  · rw [hup (Nat.sub_self n) _ rfl]; rfl

variable (T : InverseGroupSeq.{u}) in
/-- Universal cone lift `H →* T.Limit` induced by a compatible family of group homomorphisms
`f n : H →* T.obj n`. -/
def liftHom {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) : H →* T.Limit where
  toFun := Topology.InverseLimit.lift T.toInverseSeq (fun n a ↦ f n a) fun n a ↦ by
    rw [toInverseSeq_bond]; exact DFunLike.congr_fun (hf n) a
  map_one' := Limit.ext fun n ↦ (f n).map_one
  map_mul' a b := Limit.ext fun n ↦ (f n).map_mul a b

/-- Definitional unfolding of the underlying map of `ProfiniteGrp.InverseGroupSeq.liftHom`. -/
lemma liftHom_def {T : InverseGroupSeq.{u}} {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) :
    (T.liftHom f hf : H → T.Limit) =
      Topology.InverseLimit.lift T.toInverseSeq (fun n a ↦ f n a) fun n a ↦ by
        rw [toInverseSeq_bond]; exact DFunLike.congr_fun (hf n) a := rfl

@[simp, grind =]
lemma liftHom_apply {T : InverseGroupSeq.{u}} {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) (a : H) (n : ℕ) :
    T.liftHom f hf a n = f n a := rfl

/-- Postcomposing `T.liftHom f hf` with `T.proj n` recovers `f n`. -/
@[simp]
lemma liftHom_proj {T : InverseGroupSeq.{u}} {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) (n : ℕ) :
    (T.proj n).comp (T.liftHom f hf) = f n := MonoidHom.ext fun _ ↦ rfl

/-- Uniqueness of the universal cone lift into `T.Limit`: any homomorphism `g : H →* T.Limit`
whose projections match `f n` equals `T.liftHom f hf`. -/
theorem liftHom_unique {T : InverseGroupSeq.{u}} {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) {g : H →* T.Limit}
    (hg : ∀ n, (T.proj n).comp g = f n) : g = T.liftHom f hf :=
  MonoidHom.ext fun a ↦ Limit.ext fun n ↦ DFunLike.congr_fun (hg n) a

/-- The kernel of `T.liftHom f hf` equals the intersection of the kernels `(f n).ker`. -/
theorem ker_liftHom {T : InverseGroupSeq.{u}} {H : Type v} [Group H] (f : ∀ n, H →* T.obj n)
    (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) :
    (T.liftHom f hf).ker = ⨅ n, (f n).ker := by
  ext a; rw [MonoidHom.mem_ker, Subgroup.mem_iInf, Limit.ext_iff]
  simp only [liftHom_apply, Limit.one_apply, MonoidHom.mem_ker]

/-- `T.liftHom f hf` is injective if and only if the kernels `(f n).ker` have trivial
intersection. -/
theorem liftHom_injective_iff {T : InverseGroupSeq.{u}} {H : Type v} [Group H]
    (f : ∀ n, H →* T.obj n) (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) :
    Function.Injective (T.liftHom f hf) ↔ ⨅ n, (f n).ker = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_liftHom]

/-- `T.liftHom f hf` is injective whenever the kernels `(f n).ker` have trivial intersection. -/
theorem liftHom_injective {T : InverseGroupSeq.{u}} {H : Type v} [Group H]
    (f : ∀ n, H →* T.obj n) (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n)
    (hker : ⨅ n, (f n).ker = ⊥) : Function.Injective (T.liftHom f hf) :=
  (liftHom_injective_iff f hf).mpr hker

end ProjectionsAndLifts

section KernelFiltration

variable {T : InverseGroupSeq.{u}}

variable (T) in
/-- The $n$-th kernel subgroup `(T.proj n).ker` in `T.Limit`. -/
def kerSubgroup (n : ℕ) : Subgroup T.Limit := (T.proj n).ker

variable (T) in
/-- Definitional unfolding of `ProfiniteGrp.InverseGroupSeq.kerSubgroup`. -/
lemma kerSubgroup_def (n : ℕ) : T.kerSubgroup n = (T.proj n).ker := rfl

/-- Each kernel subgroup `T.kerSubgroup n` is normal in `T.Limit`. -/
instance instNormalKerSubgroup (n : ℕ) : (T.kerSubgroup n).Normal := MonoidHom.normal_ker (T.proj n)

@[simp, grind =]
lemma mem_kerSubgroup_iff {n : ℕ} {x : T.Limit} : x ∈ T.kerSubgroup n ↔ x n = 1 := Iff.rfl

/-- The kernel subgroups `T.kerSubgroup n` form a decreasing filtration of `T.Limit`. -/
theorem kerSubgroup_antitone : Antitone T.kerSubgroup := fun _ _ hmn x hx ↦ by
  rw [mem_kerSubgroup_iff] at hx ⊢; rw [← Limit.bondingHom_proj x hmn, hx, map_one]

/-- The intersection of all kernel subgroups `T.kerSubgroup n` is trivial (`⊥`). -/
@[simp]
theorem iInf_kerSubgroup_eq_bot : (⨅ n, T.kerSubgroup n) = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ Subgroup.mem_bot.mpr <|
    Limit.ext fun n ↦ mem_kerSubgroup_iff.mp (Subgroup.mem_iInf.mp hx n)

/-- A subgroup `K` of `T.Limit` has nontrivial image under `T.proj n` if and only if `K` is not
contained in `T.kerSubgroup n`. -/
theorem map_proj_ne_bot_iff (n : ℕ) (K : Subgroup T.Limit) :
    K.map (T.proj n) ≠ ⊥ ↔ ¬ K ≤ T.kerSubgroup n := by
  refine not_congr ?_; rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]; rfl

/-- If every single-step bonding homomorphism is surjective and has nontrivial kernel, then the
kernel filtration `T.kerSubgroup` is strictly decreasing. -/
theorem kerSubgroup_strictAnti_of_ker_ne_bot
    (hsurj : ∀ k, Function.Surjective (T.bond k)) (hker : ∀ k, (T.bond k).ker ≠ ⊥) :
    StrictAnti T.kerSubgroup := by
  refine strictAnti_nat_of_succ_lt fun n ↦ lt_of_le_of_ne (kerSubgroup_antitone (Nat.le_succ n))
    fun heq ↦ ?_
  obtain ⟨y, hy1⟩ := (Subgroup.ne_bot_iff_exists_ne_one (H := (T.bond n).ker)).mp (hker n)
  obtain ⟨x, hx⟩ := proj_surjective hsurj (n + 1) y.val
  have hx0 : x ∈ T.kerSubgroup n := by
    rw [mem_kerSubgroup_iff, ← Limit.bond_proj x n, ← proj_apply (n + 1) x, hx]; exact y.property
  rw [← heq] at hx0; exact hy1 (Subtype.ext (hx ▸ hx0))

/-- If every single-step bonding homomorphism is surjective and has nontrivial kernel, then
`T.Limit` is infinite. -/
theorem infinite_limit_of_surjective_of_ker_ne_bot
    (hsurj : ∀ k, Function.Surjective (T.bond k)) (hker : ∀ k, (T.bond k).ker ≠ ⊥) :
    Infinite T.Limit := by
  have hsa := kerSubgroup_strictAnti_of_ker_ne_bot hsurj hker
  choose f hf using fun n ↦ not_le_iff_exists_mem_notMem.mp (hsa (Nat.lt_succ_self n)).not_ge
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact (hf m).2 (kerSubgroup_antitone hlt (hmn ▸ (hf n).1))

end KernelFiltration

/-! ### 3. Topological and Profinite Properties -/

section Topological

variable {T : InverseGroupSeq.{u}} [∀ n, TopologicalSpace (T.obj n)]

/-- Subspace topology on `T.Limit` inherited from `Topology.InverseLimit T.toInverseSeq`. -/
instance instTopologicalSpaceLimit : TopologicalSpace T.Limit :=
  Topology.InverseLimit.instTopologicalSpace

/-- The coercion from `T.Limit` into $\prod_{n \in \mathbb{N}} G_n$ is topologically inducing. -/
lemma isInducing_coe : Topology.IsInducing (fun x : T.Limit ↦ (x : ∀ n, T.obj n)) :=
  Topology.InverseLimit.isInducing_val (C := T.toInverseSeq)

/-- The coercion from `T.Limit` into $\prod_{n \in \mathbb{N}} G_n$ is a topological embedding. -/
lemma isEmbedding_coe : Topology.IsEmbedding (fun x : T.Limit ↦ (x : ∀ n, T.obj n)) :=
  Topology.InverseLimit.isEmbedding_val (C := T.toInverseSeq)

/-- Every coordinate projection `T.proj n : T.Limit →* T.obj n` is continuous. -/
@[continuity, fun_prop]
lemma continuous_proj (n : ℕ) : Continuous (T.proj n) :=
  (continuous_apply n).comp (isInducing_coe (T := T)).continuous

/-- The universal cone lift `T.liftHom f hf : H →* T.Limit` is continuous if and only if every
coordinate homomorphism `f n` is continuous. -/
theorem continuous_liftHom_iff {H : Type v} [Group H] [TopologicalSpace H]
    (f : ∀ n, H →* T.obj n) (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n) :
    Continuous (T.liftHom f hf) ↔ ∀ n : ℕ, Continuous (f n) :=
  (isInducing_coe (T := T)).continuous_iff.trans continuous_pi_iff

/-- If every coordinate homomorphism `f n` is continuous, then `T.liftHom f hf` is continuous. -/
@[continuity, fun_prop]
theorem continuous_liftHom {H : Type v} [Group H] [TopologicalSpace H]
    (f : ∀ n, H →* T.obj n) (hf : ∀ n, (T.bond n).comp (f (n + 1)) = f n)
    (hcont : ∀ n : ℕ, Continuous (f n)) : Continuous (T.liftHom f hf) :=
  (continuous_liftHom_iff f hf).mpr hcont

/-- If every level group `T.obj n` is a topological group, then `T.Limit` is a topological
group. -/
instance instIsTopologicalGroupLimit [∀ n, IsTopologicalGroup (T.obj n)] :
    IsTopologicalGroup T.Limit :=
  Topology.IsInducing.isTopologicalGroup (MonoidHom.pi fun n ↦ T.proj n)
    (isInducing_coe (T := T))

/-- If every level group `T.obj n` is Hausdorff, then `T.Limit` is Hausdorff. -/
instance instT2SpaceLimit [∀ n, T2Space (T.obj n)] : T2Space T.Limit :=
  @Topology.InverseLimit.instT2Space T.toInverseSeq _ _

/-- If every level group `T.obj n` is totally disconnected, then `T.Limit` is totally
disconnected. -/
instance instTotallyDisconnectedSpaceLimit [∀ n, TotallyDisconnectedSpace (T.obj n)] :
    TotallyDisconnectedSpace T.Limit :=
  (isEmbedding_coe (T := T)).isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- If every level group `T.obj n` is compact Hausdorff and every single-step bonding homomorphism
`T.bond n` is continuous, then `T.Limit` is compact. -/
theorem compactSpace_of_compact_t2 [∀ n, CompactSpace (T.obj n)] [∀ n, T2Space (T.obj n)]
    (hcont : ∀ n, Continuous (T.bond n)) : CompactSpace T.Limit :=
  show CompactSpace (Topology.InverseLimit T.toInverseSeq) from
    Topology.InverseLimit.compactSpace_of_compact_t2 (C := T.toInverseSeq) hcont

end Topological

section DiscreteTower

variable {T : InverseGroupSeq.{u}} [∀ n, TopologicalSpace (T.obj n)]
  [∀ n, DiscreteTopology (T.obj n)]

/-- When every level `T.obj n` is discrete, each kernel subgroup `T.kerSubgroup n` is open in
`T.Limit`. -/
theorem isOpen_kerSubgroup (n : ℕ) : IsOpen (T.kerSubgroup n : Set T.Limit) :=
  (isOpen_discrete ({1} : Set (T.obj n))).preimage (continuous_proj n)

/-- When every level `T.obj n` is discrete, each kernel subgroup `T.kerSubgroup n` is closed in
`T.Limit`. -/
theorem isClosed_kerSubgroup (n : ℕ) : IsClosed (T.kerSubgroup n : Set T.Limit) :=
  (isClosed_discrete ({1} : Set (T.obj n))).preimage (continuous_proj n)

variable (T) in
/-- Each kernel subgroup `T.kerSubgroup n` bundled as an `OpenNormalSubgroup T.Limit` when all
levels carry the discrete topology. -/
def openNormalSubgroup (n : ℕ) : OpenNormalSubgroup T.Limit where
  toSubgroup := T.kerSubgroup n
  isOpen' := isOpen_kerSubgroup n
  isNormal' := instNormalKerSubgroup n

@[simp]
lemma toSubgroup_openNormalSubgroup (n : ℕ) :
    (T.openNormalSubgroup n : Subgroup T.Limit) = T.kerSubgroup n := rfl

@[simp]
lemma mem_openNormalSubgroup_iff {n : ℕ} {x : T.Limit} : x ∈ T.openNormalSubgroup n ↔ x n = 1 :=
  Iff.rfl

variable (T) in
/-- When every level `T.obj n` is discrete and every single-step bonding homomorphism is
surjective, `T.Limit` carries a canonical `TauCeti.FiniteQuotientTower T.Limit T.obj`. -/
def toFiniteQuotientTower (hsurj : ∀ k, Function.Surjective (T.bond k)) :
    TauCeti.FiniteQuotientTower T.Limit T.obj where
  q n := ⟨T.proj n, continuous_proj n⟩
  surjective_q n := proj_surjective hsurj n
  t {m n} h := T.bondingHom m n h
  t_q {m n} h x := Limit.bondingHom_proj x h
  separates {x} hx := by by_contra! hall; exact hx (Limit.ext fun n ↦ hall n)

@[simp]
lemma toFiniteQuotientTower_q_apply (hsurj : ∀ k, Function.Surjective (T.bond k)) (n : ℕ)
    (x : T.Limit) : (T.toFiniteQuotientTower hsurj).q n x = x n := rfl

@[simp]
lemma toFiniteQuotientTower_t (hsurj : ∀ k, Function.Surjective (T.bond k)) {m n : ℕ}
    (h : m ≤ n) : (T.toFiniteQuotientTower hsurj).t h = T.bondingHom m n h := rfl

@[simp]
lemma toFiniteQuotientTower_ker (hsurj : ∀ k, Function.Surjective (T.bond k)) (n : ℕ) :
    ((T.toFiniteQuotientTower hsurj).ker n : Subgroup T.Limit) = T.kerSubgroup n := by
  rw [TauCeti.FiniteQuotientTower.toSubgroup_ker]; ext x; rfl

end DiscreteTower

section FiniteDiscrete

variable {T : InverseGroupSeq.{u}} [∀ n, TopologicalSpace (T.obj n)]
  [∀ n, DiscreteTopology (T.obj n)] [∀ n, Finite (T.obj n)]

/-- The sequential inverse limit of finite discrete groups is compact. -/
theorem compactSpace_of_discrete_finite : CompactSpace T.Limit :=
  compactSpace_of_compact_t2 fun _ ↦ continuous_of_discreteTopology

/-- Any closed subgroup `K` of `T.Limit` (for finite discrete levels `T.obj n`) equals the
infimum of the joins `K ⊔ T.kerSubgroup n`. -/
theorem iInf_sup_kerSubgroup_eq_of_isClosed {K : Subgroup T.Limit}
    (hK : IsClosed (K : Set T.Limit)) : (⨅ n, K ⊔ T.kerSubgroup n) = K := by
  refine le_antisymm (fun x hx ↦ ?_) (le_iInf fun _ ↦ le_sup_left)
  have hc : CompactSpace T.Limit := compactSpace_of_discrete_finite
  let S : ℕ → Set T.Limit := fun n ↦ (K : Set T.Limit) ∩ (T.proj n) ⁻¹' {T.proj n x}
  have hS_anti : ∀ n, S (n + 1) ⊆ S n := fun n k ⟨hkK, hkeq⟩ ↦
    ⟨hkK, show T.proj n k = T.proj n x by
      rw [proj_apply, proj_apply, ← Limit.bond_proj k n, ← Limit.bond_proj x n]
      exact congrArg (T.bond n) hkeq⟩
  have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ by
    have hxn' : x ∈ ((K ⊔ T.kerSubgroup n : Subgroup T.Limit) : Set T.Limit) :=
      Subgroup.mem_iInf.mp hx n
    rw [Subgroup.mul_normal K (T.kerSubgroup n), Set.mem_mul] at hxn'
    obtain ⟨k, hk, u, hu, rfl⟩ := hxn'
    exact ⟨k, hk, show T.proj n k = T.proj n (k * u) by
      rw [map_mul, (hu : T.proj n u = 1), mul_one]⟩
  have hS_closed : ∀ n, IsClosed (S n) := fun n ↦
    hK.inter ((isClosed_discrete ({T.proj n x} : Set (T.obj n))).preimage (continuous_proj n))
  obtain ⟨k, hk⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hS_anti hS_ne (hS_closed 0).isCompact hS_closed
  exact (Limit.ext fun n ↦ (Set.mem_iInter.mp hk n).2) ▸ (Set.mem_iInter.mp hk 0).1

/-- An element `x : T.Limit` belongs to a closed subgroup `K` (for finite discrete levels
`T.obj n`) if and only if `T.proj n x ∈ K.map (T.proj n)` for all `n`. -/
theorem mem_of_isClosed_iff_forall_proj_mem {K : Subgroup T.Limit}
    (hK : IsClosed (K : Set T.Limit)) {x : T.Limit} :
    x ∈ K ↔ ∀ n, T.proj n x ∈ K.map (T.proj n) := by
  have hsup : (⨅ n, (K.map (T.proj n)).comap (T.proj n)) = K := by
    refine (iInf_congr fun n ↦ ?_).trans (iInf_sup_kerSubgroup_eq_of_isClosed hK)
    rw [Subgroup.comap_map_eq, kerSubgroup_def]
  conv_lhs => rw [← hsup]
  exact Subgroup.mem_iInf

end FiniteDiscrete

/-! ### 4. Shifted Kernel Inverse Sequence -/

section ShiftKernelSeq

variable (T : InverseGroupSeq.{u})

/-- The $i$-th level subgroup of the shifted kernel inverse sequence at depth $j$: the image of
`T.kerSubgroup j` under `T.proj (i + j)`. -/
def shiftKernelSubgroup (j i : ℕ) : Subgroup (T.obj (i + j)) :=
  (T.kerSubgroup j).map (T.proj (i + j))

/-- Definitional unfolding of `ProfiniteGrp.InverseGroupSeq.shiftKernelSubgroup`. -/
lemma shiftKernelSubgroup_def (j i : ℕ) :
    T.shiftKernelSubgroup j i = (T.kerSubgroup j).map (T.proj (i + j)) := rfl

lemma mem_shiftKernelSubgroup_iff {T : InverseGroupSeq.{u}} {j i : ℕ} {y : T.obj (i + j)} :
    y ∈ T.shiftKernelSubgroup j i ↔ ∃ x ∈ T.kerSubgroup j, T.proj (i + j) x = y :=
  Subgroup.mem_map

/-- When all bonding homomorphisms of `T` are surjective, `T.shiftKernelSubgroup j i` equals the
kernel of `T.bondingHom j (i + j) (Nat.le_add_left j i)`. -/
theorem shiftKernelSubgroup_eq_ker_bondingHom {T : InverseGroupSeq.{u}}
    (hsurj : ∀ k, Function.Surjective (T.bond k)) (j i : ℕ) :
    T.shiftKernelSubgroup j i = (T.bondingHom j (i + j) (Nat.le_add_left j i)).ker := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, bondingHom_comp_proj]
    exact hx
  · intro y hy
    obtain ⟨x, hxy⟩ := proj_surjective hsurj (i + j) y
    refine ⟨x, mem_kerSubgroup_iff.mpr ?_, hxy⟩
    rw [← proj_apply j x, ← bondingHom_comp_proj (Nat.le_add_left j i), MonoidHom.comp_apply, hxy]
    exact hy

/-- The shifted kernel inverse sequence at depth `j`, whose $i$-th level is the subgroup
`T.shiftKernelSubgroup j i` of `T.obj (i + j)`. -/
abbrev shiftKernelSeq (j : ℕ) : InverseGroupSeq.{u} where
  obj i := T.shiftKernelSubgroup j i
  bond i :=
    ((T.bondingHom (i + j) (i + 1 + j) (Nat.add_le_add_right (Nat.le_succ i) j)).domRestrict
      (T.shiftKernelSubgroup j (i + 1))).codRestrict (T.shiftKernelSubgroup j i) <| by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨x, hx, (DFunLike.congr_fun
          (T.bondingHom_comp_proj (Nat.add_le_add_right (Nat.le_succ i) j)) x).symm⟩

lemma shiftKernelSeq_obj (j i : ℕ) :
    (T.shiftKernelSeq j).obj i = T.shiftKernelSubgroup j i := rfl

lemma shiftKernelSeq_bond_coe (j i : ℕ) (x : (T.shiftKernelSeq j).obj (i + 1)) :
    ((T.shiftKernelSeq j).bond i x : T.obj (i + j)) =
      T.bondingHom (i + j) (i + 1 + j) (Nat.add_le_add_right (Nat.le_succ i) j) x.val := rfl

/-- For any depth `j : ℕ`, the kernel `T.kerSubgroup j` is continuously isomorphic as a topological
group to the sequential inverse limit of the shifted kernel sequence `T.shiftKernelSeq j`. (This
requires only topological space structures on each `T.obj n`, and hence holds in particular when
all levels are topological groups.) -/
def kerContinuousMulEquiv [∀ n, TopologicalSpace (T.obj n)] (j : ℕ) :
    T.kerSubgroup j ≃ₜ* (T.shiftKernelSeq j).Limit where
  toFun x :=
    Limit.mk (fun i ↦ ⟨x.val (i + j), ⟨x.val, x.property, rfl⟩⟩) fun i ↦ Subtype.ext <| by
      rw [shiftKernelSeq_bond_coe]
      exact Limit.bondingHom_proj x.val (Nat.add_le_add_right (Nat.le_succ i) j)
  invFun y :=
    ⟨Limit.mk (fun k ↦ if hjk : k < j then 1 else (by omega : (k - j) + j = k) ▸ (y (k - j)).val)
      (fun k ↦ by
        have hy0 : (Nat.zero_add j) ▸ (y 0).val = 1 := by
          obtain ⟨x, hx, hxy⟩ := (y 0).property
          have hx0 : ∀ {a : ℕ} (ha : a = j) (u : T.obj a), T.proj a x = u → ha ▸ u = 1 := by
            intro a ha u hxu; subst ha; rw [← hxu]; exact hx
          exact hx0 (Nat.zero_add j) (y 0).val hxy
        split_ifs with hk1 hk
        · exact map_one _
        · exact (hk (Nat.lt_of_succ_lt hk1)).elim
        · have hzero : ∀ (b : ℕ) (hb0 : b = 0) (hkj : k + 1 = j) (hb : b + j = k + 1),
              T.bond k (hb ▸ (y b).val) = 1 := by
            intro b hb0 hkj hb; subst hb0
            have hc1 : ∀ {a : ℕ} (ha : a = j) (hb' : 0 + j = a) (u : T.obj (0 + j)),
                hb' ▸ u = ha.symm ▸ ((Nat.zero_add j) ▸ u) := by
              intro a ha _ _; subst ha; rfl
            have hc2 : ∀ {a b : ℕ} (hab : a = b), hab ▸ (1 : T.obj a) = (1 : T.obj b) := by
              intro a b hab; subst hab; rfl
            rw [hc1 hkj hb (y 0).val, hy0, hc2 hkj.symm, map_one]
          exact hzero (k + 1 - j) (by omega) (by omega) _
        · have hstep : ∀ (a b c : ℕ) (ha : a + j = c) (hb : b + j = c + 1) (hba : b = a + 1),
              T.bond c (hb ▸ (y b).val) = ha ▸ (y a).val := by
            intro a b c ha hb hba; subst hba; subst ha
            have h1 : T.bondingHom (a + j) (a + 1 + j) (Nat.add_le_add_right (Nat.le_succ a) j)
                (y (a + 1)).val = (y a).val := congrArg Subtype.val (Limit.bond_proj y a)
            have h2 : ∀ {p q : ℕ} (hpq : q = p + 1) (hle : p ≤ q) (u : T.obj q),
                T.bondingHom p q hle u = T.bond p (hpq ▸ u) := by
              intro p q hpq _ u; cases hpq; exact T.bondingHom_succ p u
            rw [← h1, h2 hb _ (y (a + 1)).val]
          exact hstep (k - j) (k + 1 - j) k (by omega) (by omega) (by omega)),
      mem_kerSubgroup_iff.mpr <| by
        rw [Limit.mk_apply]
        split_ifs with hnj
        · exact (lt_irrefl j hnj).elim
        · obtain ⟨x, hx, hxy⟩ := (y 0).property
          have hy0 : ∀ {a : ℕ} (ha : a = j) (u : T.obj a), T.proj a x = u → ha ▸ u = 1 := by
            intro a ha u hxu; subst ha; rw [← hxu]; exact hx
          have hz0 : ∀ (a : ℕ) (ha : a = 0) (hb : a + j = j),
              hb ▸ (y a).val = (Nat.zero_add j) ▸ (y 0).val := by intro a ha _; subst ha; rfl
          rw [hz0 (j - j) (Nat.sub_self j) _, hy0 (Nat.zero_add j) (y 0).val hxy]⟩
  left_inv x := Subtype.ext <| Limit.ext fun k ↦ by
    rw [Limit.mk_apply]
    split_ifs with hk
    · have hxj : x.val j = 1 := x.property
      rw [← Limit.bondingHom_proj x.val hk.le, hxj, map_one]
    · rw [Limit.mk_apply]
      have hc : ∀ (i : ℕ) (hi : i + j = k), hi ▸ x.val (i + j) = x.val k := by
          intro i hi; subst hi; rfl
      exact hc (k - j) _
  right_inv y := Limit.ext fun i ↦ Subtype.ext <| by
    rw [Limit.mk_apply]; dsimp only; rw [Limit.mk_apply]
    split_ifs with hni
    · exact (by omega : False).elim
    · have hc : ∀ (a : ℕ) (ha : a = i) (hb : a + j = i + j), hb ▸ (y a).val = (y i).val := by
        intro a ha _; subst ha; rfl
      exact hc (i + j - j) (Nat.add_sub_cancel i j) _
  map_mul' _ _ := Limit.ext fun _ ↦ Subtype.ext rfl
  continuous_toFun :=
    (isInducing_coe (T := T.shiftKernelSeq j)).continuous_iff.mpr <|
      continuous_pi fun i ↦ Continuous.subtype_mk
        ((continuous_proj (i + j)).comp continuous_subtypeVal) _
  continuous_invFun := Continuous.subtype_mk
    ((isInducing_coe (T := T)).continuous_iff.mpr <| continuous_pi fun k ↦ by
      simp only [Function.comp_apply, Limit.mk_apply]
      by_cases hk : k < j
      · simp only [hk, ↓reduceDIte]; exact continuous_const
      · simp only [hk, ↓reduceDIte]
        have hcont : ∀ {a b : ℕ} (h : a = b),
            Continuous (fun u : T.obj a ↦ (h ▸ u : T.obj b)) := fun h ↦ by
          cases h; exact continuous_id
        exact (hcont (by omega : (k - j) + j = k)).comp
          (continuous_subtypeVal.comp (continuous_proj (T := T.shiftKernelSeq j) (k - j)))) _

@[simp, grind =]
lemma kerContinuousMulEquiv_apply {T : InverseGroupSeq.{u}} [∀ n, TopologicalSpace (T.obj n)]
    (j : ℕ) (x : T.kerSubgroup j) (i : ℕ) :
    (T.kerContinuousMulEquiv j x i : T.obj (i + j)) = x.val (i + j) := rfl

@[simp]
lemma kerContinuousMulEquiv_symm_apply {T : InverseGroupSeq.{u}} [∀ n, TopologicalSpace (T.obj n)]
    (j i : ℕ) (y : (T.shiftKernelSeq j).Limit) :
    ((T.kerContinuousMulEquiv j).symm y).val (i + j) = (y i).val := by
  rw [← kerContinuousMulEquiv_apply j _ i, ContinuousMulEquiv.apply_symm_apply]

@[simp]
lemma kerContinuousMulEquiv_symm_apply_of_lt {T : InverseGroupSeq.{u}}
    [∀ n, TopologicalSpace (T.obj n)] {j k : ℕ} (hk : k < j) (y : (T.shiftKernelSeq j).Limit) :
    ((T.kerContinuousMulEquiv j).symm y).val k = 1 := by
  have hx0 : ((T.kerContinuousMulEquiv j).symm y).val j = 1 :=
      ((T.kerContinuousMulEquiv j).symm y).property
  rw [← Limit.bondingHom_proj ((T.kerContinuousMulEquiv j).symm y).val hk.le, hx0, map_one]

end ShiftKernelSeq

/-! ### 5. Positive Witnesses and Non-Surjective Bond Counterexample -/

section Witnesses

/-- The $2$-adic finite quotient inverse sequence $(\mathbb{Z}/2^{n+1}\mathbb{Z})_{n \in
\mathbb{N}}$ with canonical modular reduction bonding homomorphisms, realized on
`ProfiniteGrp.ofFiniteGrp` so every level carries the canonical discrete profinite topology without
orphan instances. -/
noncomputable abbrev twoAdicSeq : InverseGroupSeq.{0} where
  obj n := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod (2 ^ (n + 1)))))
  bond n := (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (n + 1)))
    (ZMod (2 ^ (n + 1)))).toAddMonoidHom.toMultiplicative

private lemma twoAdicSeq_bond_surjective (k : ℕ) : Function.Surjective (twoAdicSeq.bond k) :=
  ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ (k + 1)))

private lemma twoAdicSeq_bond_ker_ne_bot (k : ℕ) : (twoAdicSeq.bond k).ker ≠ ⊥ := by
  refine (Subgroup.ne_bot_iff_exists_ne_one (H := (twoAdicSeq.bond k).ker)).mpr ?_
  let g : Multiplicative (ZMod (2 ^ (k + 2))) :=
    Multiplicative.ofAdd ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))
  have hg : (twoAdicSeq.bond k) g = 1 := by
    change Multiplicative.ofAdd (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1)))
      (ZMod (2 ^ (k + 1))) ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))) = 1
    rw [map_natCast, ZMod.natCast_self]; rfl
  refine ⟨⟨g, hg⟩, fun h1 ↦ ?_⟩
  have h0 : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) = 0 :=
    congrArg (Multiplicative.toAdd ∘ Subtype.val) h1
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact (Nat.not_dvd_of_pos_of_lt (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (k + 1)))) h0

/-- Positive nontrivial profinite witness for `InverseGroupSeq.const`: the constant sequence on
`ℤ/2ℤ` has a nontrivial compact, totally disconnected, Hausdorff topological group limit. -/
theorem nontrivial_limit_const_zmodTwo :
    let G := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
    let C := InverseGroupSeq.const G
    Nontrivial C.Limit ∧ IsTopologicalGroup C.Limit ∧ CompactSpace C.Limit ∧
      TotallyDisconnectedSpace C.Limit ∧ T2Space C.Limit := by
  intro G C
  have hnt : Nontrivial G := inferInstanceAs (Nontrivial (Multiplicative (ZMod 2)))
  have hlim : Nontrivial C.Limit :=
    show Nontrivial (Topology.InverseLimit (Topology.InverseSeq.const G)) from
      (Topology.InverseLimit.equivConst G).nontrivial
  exact ⟨hlim, inferInstance, compactSpace_of_compact_t2 fun _ ↦ continuous_id,
    inferInstance, inferInstance⟩

/-- Positive infinite profinite witness: the $2$-adic sequence `twoAdicSeq` has an infinite,
compact, totally disconnected, Hausdorff topological limit group with strictly decreasing kernel
filtration. -/
theorem twoAdicSeq_profinite_and_infinite :
    IsTopologicalGroup twoAdicSeq.Limit ∧ CompactSpace twoAdicSeq.Limit ∧
      TotallyDisconnectedSpace twoAdicSeq.Limit ∧ T2Space twoAdicSeq.Limit ∧
      StrictAnti twoAdicSeq.kerSubgroup ∧ Infinite twoAdicSeq.Limit := by
  refine ⟨inferInstance, ?_, inferInstance, inferInstance,
    kerSubgroup_strictAnti_of_ker_ne_bot twoAdicSeq_bond_surjective twoAdicSeq_bond_ker_ne_bot,
    infinite_limit_of_surjective_of_ker_ne_bot twoAdicSeq_bond_surjective
      twoAdicSeq_bond_ker_ne_bot⟩
  exact compactSpace_of_compact_t2 fun n ↦ by
    have : Finite (twoAdicSeq.obj (n + 1)) :=
      inferInstanceAs (Finite (Multiplicative (ZMod (2 ^ (n + 2)))))
    exact continuous_of_discreteTopology

/-- Constant `ℤ/2ℤ` level sequence with trivial single-step bonding homomorphisms (`bond _ := 1`),
witnessing the sharpness of `proj_surjective`. -/
noncomputable abbrev trivialBondZModTwoSeq : InverseGroupSeq.{0} where
  obj _ := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Multiplicative (ZMod 2)))
  bond _ := 1

/-- Negative sharpness witness: dropping the surjectivity hypothesis on single-step bonding maps in
`proj_surjective` breaks surjectivity of `proj 0` (even when all levels are finite discrete
nontrivial profinite groups), as witnessed by `trivialBondZModTwoSeq`. -/
theorem not_surjective_proj_trivialBondZModTwoSeq :
    ¬ Function.Surjective (trivialBondZModTwoSeq.proj 0) ∧
      Subsingleton trivialBondZModTwoSeq.Limit := by
  have hsub : Subsingleton trivialBondZModTwoSeq.Limit := ⟨fun x y ↦ Limit.ext fun n ↦
    (Limit.bond_proj x n).symm.trans (Limit.bond_proj y n)⟩
  refine ⟨fun hsurj ↦ ?_, hsub⟩
  let g₁ : trivialBondZModTwoSeq.obj 0 :=
    (Multiplicative.ofAdd (1 : ZMod 2) : Multiplicative (ZMod 2))
  obtain ⟨x, hx⟩ := hsurj g₁
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (congrArg (Multiplicative.toAdd (α := ZMod 2)) (hx.symm.trans (Limit.bond_proj x 0).symm))

end Witnesses

end InverseGroupSeq

end ProfiniteGrp
