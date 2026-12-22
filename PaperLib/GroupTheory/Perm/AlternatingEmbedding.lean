module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Filter.Cofinite

/-!
# Nonabelian Simplicity and Group Embeddings into Alternating Groups

This module characterizes noncommutativity and nonabelian simplicity of finite alternating groups
$\mathrm{Alt}(\Omega)$, constructs the parity-compensating embedding
$\mathrm{Sym}(\Omega) \hookrightarrow \mathrm{Alt}(\Omega \sqcup \mathrm{Fin}\,2)$ and canonical
monotone inclusions $A_m \hookrightarrow A_n$ ($m \le n$), derives the alternating Cayley theorem
embedding any finite group $H$ into $A_n$ whenever $|H| + 2 \le n$ (and hence eventually and
infinitely often along any sequence tending to infinity), and records concrete positive, negative,
and sharpness witnesses on $A_3$, $A_4$, $A_5$, and $A_9$.

## Main declarations

- `Equiv.Perm.alternatingGroup_not_isMulCommutative_of_four_le`,
  `alternatingGroup.instIsNonabelianSimple`, `alternatingGroup.isNonabelianSimple_fin`:
  noncommutativity of $\mathrm{Alt}(\Omega)$ for $|\Omega| \ge 4$ and `Group.IsNonabelianSimple`
  for $|\Omega| \ge 5$ and $A_n$ ($n \ge 5$).
- `Equiv.Perm.toAlternatingSumFinTwoHom`, `Equiv.Perm.coe_toAlternatingSumFinTwoHom`,
  `Equiv.Perm.toAlternatingSumFinTwoHom_apply_inl`,
  `Equiv.Perm.toAlternatingSumFinTwoHom_apply_inr`,
  `Equiv.Perm.toAlternatingSumFinTwoHom_injective`, `Equiv.Perm.toAlternatingSumFinTwoHom_inj`:
  the parity-compensating injective homomorphism
  $\mathrm{Sym}(\Omega) \to^* \mathrm{Alt}(\Omega \sqcup \mathrm{Fin}\,2)$.
- `alternatingGroup.castLEHom`, `alternatingGroup.coe_castLEHom`,
  `alternatingGroup.castLEHom_apply_castLE`, `alternatingGroup.castLEHom_apply_of_le`,
  `alternatingGroup.castLEHom_self`, `alternatingGroup.castLEHom_comp`,
  `alternatingGroup.castLEHom_injective`, `alternatingGroup.castLEHom_inj`: canonical inclusions
  $A_m \to^* A_n$ ($m \le n$) via `Equiv.Perm.extendDomainHom` and `Fin.castLEEmb`.
- `Group.exists_injective_alternatingGroup_fin`, `Group.exists_injective_alternatingGroup`,
  `Group.eventually_exists_injective_alternatingGroup_fin`,
  `Group.infinite_exists_injective_alternatingGroup_fin`,
  `Group.eventually_isNonabelianSimple_alternatingGroup_fin`: finite-group embeddings into
  alternating groups and asymptotic nonabelian-simple realizations.
- `alternatingGroup.not_isNonabelianSimple_fin_three`,
  `alternatingGroup.not_isNonabelianSimple_fin_four`,
  `alternatingGroup.not_exists_injective_multiplicative_zmod_seven_fin_five`,
  `alternatingGroup.exists_injective_multiplicative_zmod_five_fin_five`,
  `alternatingGroup.exists_injective_multiplicative_zmod_seven_fin_nine`: concrete positive,
  negative, and sharpness witnesses.
-/

@[expose] public section

section NonabelianSimplicity

namespace Equiv.Perm

/-- When $|\alpha| \ge 4$, the alternating group $\mathrm{Alt}(\alpha)$ is nonabelian. -/
theorem alternatingGroup_not_isMulCommutative_of_four_le
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 4 ≤ Nat.card α) :
    ¬ IsMulCommutative (alternatingGroup α) := fun hc ↦ by
  have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc
  omega

end Equiv.Perm

namespace alternatingGroup

/-- When $|\alpha| \ge 5$, the alternating group $\mathrm{Alt}(\alpha)$ is a nonabelian simple
group. -/
theorem instIsNonabelianSimple {α : Type*} [Fintype α] [DecidableEq α] (hα : 5 ≤ Nat.card α) :
    Group.IsNonabelianSimple (alternatingGroup α) :=
  Group.isNonabelianSimple_iff.mpr
    ⟨alternatingGroup.isSimpleGroup hα,
      Equiv.Perm.alternatingGroup_not_isMulCommutative_of_four_le (Nat.le_trans (by decide) hα)⟩

/-- For every $n \ge 5$, the alternating group $A_n$ on $\mathrm{Fin}\,n$ is nonabelian simple. -/
theorem isNonabelianSimple_fin {n : ℕ} (hn : 5 ≤ n) :
    Group.IsNonabelianSimple (alternatingGroup (Fin n)) :=
  instIsNonabelianSimple (by simpa using hn)

end alternatingGroup

end NonabelianSimplicity

section AlternatingEmbeddings

namespace Equiv.Perm

/-- The parity-compensating embedding $\mathrm{Sym}(\alpha) \hookrightarrow
\mathrm{Alt}(\alpha \sqcup \mathrm{Fin}\,2)$ sending $\sigma$ to $\sigma$ on $\alpha$ paired
with the identity on $\mathrm{Fin}\,2$ when $\sigma$ is even and $(0\,1)$ when $\sigma$ is odd. -/
def toAlternatingSumFinTwoHom {α : Type*} [Fintype α] [DecidableEq α] :
    Equiv.Perm α →* alternatingGroup (α ⊕ Fin 2) where
  toFun σ :=
    ⟨Equiv.Perm.sumCongr σ (if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1), by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_sumCongr]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]⟩
  map_one' := by
    ext : 1
    simp
  map_mul' σ τ := by
    ext : 1
    change Equiv.Perm.sumCongr (σ * τ)
        (if Equiv.Perm.sign (σ * τ) = 1 then 1 else Equiv.swap (0 : Fin 2) 1) =
      Equiv.Perm.sumCongr σ (if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1) *
        Equiv.Perm.sumCongr τ (if Equiv.Perm.sign τ = 1 then 1 else Equiv.swap 0 1)
    rw [Equiv.Perm.sumCongr_mul, Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
      simp [hσ, hτ]

/-- Unfolded permutation value of `Equiv.Perm.toAlternatingSumFinTwoHom`. -/
theorem coe_toAlternatingSumFinTwoHom {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (toAlternatingSumFinTwoHom σ : Equiv.Perm (α ⊕ Fin 2)) =
      Equiv.Perm.sumCongr σ (if Equiv.Perm.sign σ = 1 then 1 else Equiv.swap 0 1) :=
  rfl

/-- `Equiv.Perm.toAlternatingSumFinTwoHom` acts by $\sigma$ on the left summand $\alpha$. -/
@[simp]
theorem toAlternatingSumFinTwoHom_apply_inl {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (a : α) :
    (toAlternatingSumFinTwoHom σ : Equiv.Perm (α ⊕ Fin 2)) (Sum.inl a) = Sum.inl (σ a) := by
  simp [coe_toAlternatingSumFinTwoHom]

/-- `Equiv.Perm.toAlternatingSumFinTwoHom` acts on the auxiliary $\mathrm{Fin}\,2$ summand by the
identity for even $\sigma$ and by $(0\,1)$ for odd $\sigma$. -/
@[simp]
theorem toAlternatingSumFinTwoHom_apply_inr {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (i : Fin 2) :
    (toAlternatingSumFinTwoHom σ : Equiv.Perm (α ⊕ Fin 2)) (Sum.inr i) =
      Sum.inr (if Equiv.Perm.sign σ = 1 then i else Equiv.swap 0 1 i) := by
  simp only [coe_toAlternatingSumFinTwoHom, Equiv.Perm.sumCongr_apply, Sum.map_inr]
  split_ifs <;> rfl

/-- `Equiv.Perm.toAlternatingSumFinTwoHom` is injective. -/
theorem toAlternatingSumFinTwoHom_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (toAlternatingSumFinTwoHom (α := α)) := by
  intro σ τ h
  ext a
  have ha := DFunLike.congr_fun (congrArg Subtype.val h) (Sum.inl a)
  simpa using ha

/-- Equality of images under `Equiv.Perm.toAlternatingSumFinTwoHom` reduces to equality of
permutations. -/
@[simp]
theorem toAlternatingSumFinTwoHom_inj {α : Type*} [Fintype α] [DecidableEq α]
    {σ τ : Equiv.Perm α} :
    toAlternatingSumFinTwoHom σ = toAlternatingSumFinTwoHom τ ↔ σ = τ :=
  toAlternatingSumFinTwoHom_injective.eq_iff

end Equiv.Perm

namespace alternatingGroup

/-- Canonical inclusion $A_m \hookrightarrow A_n$ ($m \le n$) extending permutations on
$\mathrm{Fin}\,m$ by fixing all indices $\ge m$ in $\mathrm{Fin}\,n$. -/
def castLEHom {m n : ℕ} (h : m ≤ n) :
    alternatingGroup (Fin m) →* alternatingGroup (Fin n) where
  toFun σ :=
    ⟨Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange (σ : Equiv.Perm (Fin m)), by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.extendDomainHom_apply,
        Equiv.Perm.sign_extendDomain]
      exact Equiv.Perm.mem_alternatingGroup.mp σ.property⟩
  map_one' := by
    ext : 1
    exact map_one (Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange)
  map_mul' σ τ := by
    ext : 1
    exact map_mul (Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange) σ.val τ.val

/-- Unfolded permutation value of `alternatingGroup.castLEHom`. -/
theorem coe_castLEHom {m n : ℕ} (h : m ≤ n) (σ : alternatingGroup (Fin m)) :
    (castLEHom h σ : Equiv.Perm (Fin n)) =
      Equiv.Perm.extendDomainHom (Fin.castLEEmb h).toEquivRange (σ : Equiv.Perm (Fin m)) :=
  rfl

/-- `alternatingGroup.castLEHom` acts on cast indices `< m` by applying $\sigma$ inside
$\mathrm{Fin}\,m$. -/
@[simp]
theorem castLEHom_apply_castLE {m n : ℕ} (h : m ≤ n) (σ : alternatingGroup (Fin m))
    (i : Fin m) :
    (castLEHom h σ : Equiv.Perm (Fin n)) (Fin.castLE h i) =
      Fin.castLE h ((σ : Equiv.Perm (Fin m)) i) := by
  rw [coe_castLEHom, Equiv.Perm.extendDomainHom_apply]
  convert! Equiv.Perm.extendDomain_apply_image
    (σ : Equiv.Perm (Fin m)) (Fin.castLEEmb h).toEquivRange i

/-- `alternatingGroup.castLEHom` fixes every index $j \in \mathrm{Fin}\,n$ with $m \le j$. -/
@[simp]
theorem castLEHom_apply_of_le {m n : ℕ} (h : m ≤ n) (σ : alternatingGroup (Fin m))
    {j : Fin n} (hj : m ≤ (j : ℕ)) :
    (castLEHom h σ : Equiv.Perm (Fin n)) j = j := by
  rw [coe_castLEHom, Equiv.Perm.extendDomainHom_apply, Equiv.Perm.extendDomain_apply_not_subtype]
  rintro ⟨i, hi⟩
  have hij : (i : ℕ) = (j : ℕ) := by simpa using congrArg Fin.val hi
  exact absurd (hij ▸ i.isLt) (Nat.not_lt_of_ge hj)

/-- `alternatingGroup.castLEHom` on equal sizes ($n \le n$) is the identity homomorphism. -/
@[simp]
theorem castLEHom_self {n : ℕ} (h : n ≤ n) :
    castLEHom h = MonoidHom.id (alternatingGroup (Fin n)) := by
  ext σ i
  have hi : Fin.castLE h i = i := by ext; rfl
  simpa [hi] using congrArg Fin.val (castLEHom_apply_castLE h σ i)

/-- Functoriality of `alternatingGroup.castLEHom` under chained inequalities $k \le m \le n$. -/
theorem castLEHom_comp {k m n : ℕ} (h₁ : k ≤ m) (h₂ : m ≤ n) :
    (castLEHom h₂).comp (castLEHom h₁) = castLEHom (h₁.trans h₂) := by
  ext σ j
  by_cases hj₁ : (j : ℕ) < k
  · let i : Fin k := ⟨j.val, hj₁⟩
    have hj_k : j = Fin.castLE (h₁.trans h₂) i := by ext; rfl
    have hj_m : j = Fin.castLE h₂ (Fin.castLE h₁ i) := by ext; rfl
    rw [MonoidHom.comp_apply]
    conv_lhs => rw [hj_m]
    conv_rhs => rw [hj_k]
    simp only [castLEHom_apply_castLE]
    rfl
  · have hkj : k ≤ (j : ℕ) := Nat.le_of_not_lt hj₁
    by_cases hj₂ : (j : ℕ) < m
    · let i' : Fin m := ⟨j.val, hj₂⟩
      have hj_m : j = Fin.castLE h₂ i' := by ext; rfl
      rw [MonoidHom.comp_apply]
      conv_lhs => rw [hj_m]
      rw [castLEHom_apply_castLE, castLEHom_apply_of_le h₁ σ hkj, ← hj_m,
        castLEHom_apply_of_le (h₁.trans h₂) σ hkj]
    · have hmj : m ≤ (j : ℕ) := Nat.le_of_not_lt hj₂
      simp [hmj, hkj]

/-- `alternatingGroup.castLEHom` is injective. -/
theorem castLEHom_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (castLEHom h) := by
  intro σ τ hst
  refine Subtype.ext (Equiv.Perm.ext fun i ↦ Fin.castLE_injective h ?_)
  simpa using DFunLike.congr_fun (congrArg Subtype.val hst) (Fin.castLE h i)

/-- Equality of images under `alternatingGroup.castLEHom` reduces to equality in
$A_m$. -/
@[simp]
theorem castLEHom_inj {m n : ℕ} (h : m ≤ n) {σ τ : alternatingGroup (Fin m)} :
    castLEHom h σ = castLEHom h τ ↔ σ = τ :=
  castLEHom_injective h |>.eq_iff

end alternatingGroup

namespace Group

universe v

/-- *Alternating Cayley theorem*: every finite group $H$ embeds injectively into $A_n$ whenever
$|H| + 2 \le n$. -/
theorem exists_injective_alternatingGroup_fin (H : Type v) [Group H] [Finite H] {n : ℕ}
    (hn : Nat.card H + 2 ≤ n) :
    ∃ φ : H →* alternatingGroup (Fin n), Function.Injective φ := by
  let e : H ≃ Fin (Nat.card H) := Finite.equivFin H
  let φ₁ : H →* Equiv.Perm (Fin (Nat.card H)) :=
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H H)
  let φ₂ : Equiv.Perm (Fin (Nat.card H)) →* alternatingGroup (Fin (Nat.card H + 2)) :=
    (Equiv.altCongrHom finSumFinEquiv).toMonoidHom.comp Equiv.Perm.toAlternatingSumFinTwoHom
  refine ⟨(alternatingGroup.castLEHom hn).comp (φ₂.comp φ₁), ?_⟩
  refine (alternatingGroup.castLEHom_injective hn).comp ?_
  refine ((Equiv.altCongrHom finSumFinEquiv).injective.comp
    Equiv.Perm.toAlternatingSumFinTwoHom_injective).comp ?_
  exact e.permCongrHom.injective.comp (MulAction.toPerm_injective (α := H) (β := H))

/-- Every finite group $H$ embeds injectively into $\mathrm{Alt}(\alpha)$ whenever
$|H| + 2 \le |\alpha|$. -/
theorem exists_injective_alternatingGroup (H : Type v) [Group H] [Finite H]
    {α : Type*} [Fintype α] [DecidableEq α] (hα : Nat.card H + 2 ≤ Nat.card α) :
    ∃ φ : H →* alternatingGroup α, Function.Injective φ := by
  obtain ⟨φ, hφ⟩ := exists_injective_alternatingGroup_fin H hα
  let e : Fin (Nat.card α) ≃ α :=
    (finCongr Nat.card_eq_fintype_card).trans (Fintype.equivFin α).symm
  exact ⟨(Equiv.altCongrHom e).toMonoidHom.comp φ, (Equiv.altCongrHom e).injective.comp hφ⟩

/-- For any sequence $f : \mathbb{N} \to \mathbb{N}$ tending to infinity, a finite group $H$
embeds injectively into $A_{f(k)}$ for all sufficiently large $k$. -/
theorem eventually_exists_injective_alternatingGroup_fin (H : Type v) [Group H] [Finite H]
    {f : ℕ → ℕ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ᶠ k in Filter.atTop, ∃ φ : H →* alternatingGroup (Fin (f k)), Function.Injective φ :=
  (hf.eventually_ge_atTop (Nat.card H + 2)).mono fun _ hk ↦
    exists_injective_alternatingGroup_fin H hk

/-- For any sequence $f : \mathbb{N} \to \mathbb{N}$ tending to infinity, there are infinitely many
indices $k \in \mathbb{N}$ such that $H$ embeds injectively into $A_{f(k)}$. -/
theorem infinite_exists_injective_alternatingGroup_fin (H : Type v) [Group H] [Finite H]
    {f : ℕ → ℕ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Set.Infinite {k : ℕ | ∃ φ : H →* alternatingGroup (Fin (f k)), Function.Injective φ} :=
  Nat.frequently_atTop_iff_infinite.mp
    (eventually_exists_injective_alternatingGroup_fin H hf).frequently

/-- For any sequence $f : \mathbb{N} \to \mathbb{N}$ tending to infinity, $A_{f(k)}$ is eventually
a nonabelian simple group. -/
theorem eventually_isNonabelianSimple_alternatingGroup_fin {f : ℕ → ℕ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ᶠ k in Filter.atTop, Group.IsNonabelianSimple (alternatingGroup (Fin (f k))) :=
  (hf.eventually_ge_atTop 5).mono fun _ hk ↦ alternatingGroup.isNonabelianSimple_fin hk

end Group

end AlternatingEmbeddings

section ConcreteWitnesses

namespace alternatingGroup

/-- The alternating group $A_3$ is simple and abelian, hence not nonabelian simple. -/
theorem not_isNonabelianSimple_fin_three :
    ¬ Group.IsNonabelianSimple (alternatingGroup (Fin 3)) := fun h ↦
  h.not_isMulCommutative (alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp))

/-- The alternating group $A_4$ is nonabelian but not simple, hence not nonabelian simple. -/
theorem not_isNonabelianSimple_fin_four :
    ¬ Group.IsNonabelianSimple (alternatingGroup (Fin 4)) := fun h ↦
  alternatingGroup.not_isSimpleGroup_fin_four (Group.isNonabelianSimple_iff.mp h).1

/-- No injective homomorphism exists from $\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z})$ into
$A_5$, since $7 \nmid |A_5| = 60$. -/
theorem not_exists_injective_multiplicative_zmod_seven_fin_five :
    ¬ ∃ φ : Multiplicative (ZMod 7) →* alternatingGroup (Fin 5), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have hdvd : Nat.card (Multiplicative (ZMod 7)) ∣ Nat.card (alternatingGroup (Fin 5)) :=
    Subgroup.card_dvd_of_injective φ hφ
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, nat_card_alternatingGroup,
    Nat.card_fin] at hdvd
  exact absurd hdvd (by decide)

/-- The cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/5\mathbb{Z})$ embeds injectively into
$A_5$ via powers of the $5$-cycle `finRotate 5`, showing that the Cayley threshold $|H| + 2 \le n$
is sufficient rather than necessary. -/
theorem exists_injective_multiplicative_zmod_five_fin_five :
    ∃ φ : Multiplicative (ZMod 5) →* alternatingGroup (Fin 5), Function.Injective φ := by
  let c : alternatingGroup (Fin 5) :=
    ⟨finRotate 5, Equiv.Perm.finRotate_bit1_mem_alternatingGroup (n := 2)⟩
  have hord : orderOf c = 5 := by
    rw [Subgroup.orderOf_mk, (isCycle_finRotate (n := 3)).orderOf,
      supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]
  have hcard : Nat.card (Subgroup.zpowers c) = 5 := by
    rw [Nat.card_zpowers, hord]
  let g : Subgroup.zpowers c := ⟨c, Subgroup.mem_zpowers c⟩
  have hgen : ∀ x : Subgroup.zpowers c, x ∈ Subgroup.zpowers g :=
    fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩
  let e : Multiplicative (ZMod 5) ≃* Subgroup.zpowers c := zmodMulEquivOfGenerator hgen hcard
  exact ⟨(Subgroup.zpowers c).subtype.comp e.toMonoidHom,
    (Subgroup.subtype_injective _).comp e.injective⟩

/-- Raising the degree to $9 = |\mathbb{Z}/7\mathbb{Z}| + 2$ guarantees an injective embedding
$\mathrm{Multiplicative}(\mathbb{Z}/7\mathbb{Z}) \hookrightarrow A_9$. -/
theorem exists_injective_multiplicative_zmod_seven_fin_nine :
    ∃ φ : Multiplicative (ZMod 7) →* alternatingGroup (Fin 9), Function.Injective φ :=
  Group.exists_injective_alternatingGroup_fin (Multiplicative (ZMod 7)) <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end alternatingGroup

end ConcreteWitnesses
