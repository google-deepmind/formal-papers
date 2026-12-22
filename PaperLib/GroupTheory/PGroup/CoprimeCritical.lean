module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.Subgroup.Cover.Splitting
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Module.ZMod.MulAut

/-!
# Coprime-Critical Automorphism Actions and Hall's Special $p$-Group Theorem

Let a finite group $A$ act by automorphisms on a finite $q$-group $Q$ ($q$ prime) with
$\gcd(|A|, q) = 1$, such that $A$ acts nontrivially on $Q$ while centralizing every proper
$A$-invariant subgroup of $Q$. Philip Hall proved that $Q$ is necessarily a special $q$-group
(`IsSpecialPGroup q Q`) with $\Phi(Q) = [Q, Q]$, that $A$ centralizes $\Phi(Q)$, and that $A$ acts
irreducibly and nontrivially on the elementary abelian Frattini quotient $Q / \Phi(Q)$.

We develop:
1. Reusable invariance (`Subgroup.IsAutInvariant`), centralization (`Subgroup.IsAutCentralized`),
   and irreducibility (`Subgroup.IsIrreducibleAutAction`) predicates for group actions via
   `φ : A →* MulAut Q`, together with lattice closure, characteristicity (`frattini`,
   `commutator`, `Subgroup.center`, `Subgroup.ohm`, `Subgroup.agemo`), and `MulAut.mapQuotient`
   correspondence.
2. Coprime agemo-ohm rigidity on commutative groups
   (`Subgroup.eq_one_of_coprime_aut_centralizes_agemo_and_ohm`), Maschke complementation on
   $Q / \Phi(Q)$, and Hall's theorem on minimal coprime automorphism groups of finite $q$-groups
   (`IsPGroup.isSpecialPGroup_of_coprime_aut_centralizes_proper`,
   `IsPGroup.frattini_eq_commutator_of_coprime_aut_centralizes_proper`,
   `IsPGroup.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper`, and
   `IsPGroup.special_and_irreducible_of_coprime_aut_centralizes_proper`), plus internal
   conjugation corollaries for normal $q$-subgroups using `PaperLib.Subgroup.conjNormalHom`
   (`Subgroup.conjNormalHom_eq_one_iff`,
   `IsPGroup.isSpecialPGroup_and_irreducible_of_coprime_conjNormalHom_centralizes_proper`,
   `IsPGroup.isSpecialPGroup_and_irreducible_of_coprime_normalizer_le_centralizer`).
3. Concrete `[Nontrivial]` abelian and non-abelian witnesses for `Multiplicative (ZMod 3)` acting
   on `Multiplicative (ZMod 2 × ZMod 2)` and `QuaternionGroup 2` ($Q_8$), alongside a coprimality
   sharpness counterexample for `Multiplicative (ZMod 2)` acting by inversion on
   `Multiplicative (ZMod 4)`.

## Main declarations

* `Subgroup.IsAutInvariant`, `Subgroup.isAutInvariant_def`, `Subgroup.isAutInvariant_iff`,
  `Subgroup.IsAutCentralized`, `Subgroup.isAutCentralized_def`, `Subgroup.isAutCentralized_iff`,
  `Subgroup.IsIrreducibleAutAction`, `Subgroup.isIrreducibleAutAction_def`,
  `Subgroup.isIrreducibleAutAction_iff`.
* `Subgroup.eq_one_of_coprime_aut_centralizes_agemo_and_ohm`,
  `IsPGroup.mapQuotient_frattini_comp_ne_one_of_coprime`,
  `IsPGroup.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper`,
  `IsPGroup.frattini_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper`,
  `IsPGroup.frattini_eq_commutator_of_coprime_aut_centralizes_proper`,
  `IsPGroup.commutator_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper`,
  `IsPGroup.isSpecialPGroup_of_coprime_aut_centralizes_proper`,
  `IsPGroup.isIrreducibleAutAction_mapQuotient_commutator_of_coprime_aut_centralizes_proper`,
  `IsPGroup.special_and_irreducible_of_coprime_aut_centralizes_proper`.
* `Subgroup.conjNormalHom_eq_one_iff`,
  `IsPGroup.isSpecialPGroup_and_irreducible_of_coprime_conjNormalHom_centralizes_proper`,
  `IsPGroup.isSpecialPGroup_and_irreducible_of_coprime_normalizer_le_centralizer`.
* `Group.kleinFourOrderThreeAut`, `Group.kleinFourOrderThreeAction`,
  `Group.isIrreducibleAutAction_kleinFourOrderThreeAction`,
  `Group.isSpecialPGroup_two_of_kleinFourOrderThreeAction`,
  `Group.quaternionImaginaryCycleAut`, `Group.quaternionOrderThreeAction`,
  `Group.isAutCentralized_of_lt_top_quaternionOrderThreeAction`,
  `Group.isSpecialPGroup_and_irreducible_quaternionOrderThreeAction`,
  `Group.zmodFourInvAut`, `Group.zmodFourInvAction`,
  `Group.not_isSpecialPGroup_two_multiplicative_zmod_four`.

## References

* Simon R. Blackburn, William Cocke, Andrew Misseldine, Geetha Venkataraman, *Exponent-Critical
  Groups*, arXiv:2401.07834 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace Subgroup

/-! ### 1. Invariant, centralized, and irreducible automorphism actions -/

section AutPredicatesMonoid

variable {Q A : Type*} [Group Q] [Monoid A]

/-- A subgroup $H \le Q$ is invariant under $\varphi : A \to_* \mathrm{Aut}(Q)$ if
$\varphi(a)(H) \le H$ for every $a \in A$. -/
def IsAutInvariant (φ : A →* MulAut Q) (H : Subgroup Q) : Prop :=
  ∀ a : A, H.map (φ a : Q →* Q) ≤ H

/-- Definitional unfolding of `Subgroup.IsAutInvariant`. -/
theorem isAutInvariant_def (φ : A →* MulAut Q) (H : Subgroup Q) :
    H.IsAutInvariant φ = ∀ a : A, H.map (φ a : Q →* Q) ≤ H := (rfl)

/-- Subgroup-map characterization of `Subgroup.IsAutInvariant`. -/
theorem isAutInvariant_iff {φ : A →* MulAut Q} {H : Subgroup Q} :
    H.IsAutInvariant φ ↔ ∀ a : A, H.map (φ a : Q →* Q) ≤ H := Iff.rfl

/-- Elementwise membership characterization of `Subgroup.IsAutInvariant`. -/
theorem isAutInvariant_iff_forall_mem {φ : A →* MulAut Q} {H : Subgroup Q} :
    H.IsAutInvariant φ ↔ ∀ a : A, ∀ x ∈ H, φ a x ∈ H :=
  ⟨fun h a _ hx ↦ map_le_iff_le_comap.mp (h a) hx,
    fun h a ↦ map_le_iff_le_comap.mpr fun _ hx ↦ h a _ hx⟩

/-- An `φ`-invariant subgroup is closed under applying `φ a` for every `a : A`. -/
theorem IsAutInvariant.apply_mem {φ : A →* MulAut Q} {H : Subgroup Q}
    (h : H.IsAutInvariant φ) (a : A) {x : Q} (hx : x ∈ H) : φ a x ∈ H :=
  isAutInvariant_iff_forall_mem.mp h a x hx

/-- The trivial subgroup `⊥` is invariant under every automorphism action. -/
theorem isAutInvariant_bot (φ : A →* MulAut Q) : (⊥ : Subgroup Q).IsAutInvariant φ :=
  isAutInvariant_iff_forall_mem.mpr fun a _ hx ↦ by
    rw [mem_bot.mp hx, map_one]; exact one_mem ⊥

/-- The improper subgroup `⊤` is invariant under every automorphism action. -/
theorem isAutInvariant_top (φ : A →* MulAut Q) : (⊤ : Subgroup Q).IsAutInvariant φ :=
  isAutInvariant_iff_forall_mem.mpr fun _ _ _ ↦ mem_top _

/-- The join `H ⊔ K` of two `φ`-invariant subgroups is `φ`-invariant. -/
theorem IsAutInvariant.sup {φ : A →* MulAut Q} {H K : Subgroup Q}
    (hH : H.IsAutInvariant φ) (hK : K.IsAutInvariant φ) : (H ⊔ K).IsAutInvariant φ := fun a ↦ by
  rw [map_sup]
  exact sup_le ((hH a).trans le_sup_left) ((hK a).trans le_sup_right)

/-- The meet `H ⊓ K` of two `φ`-invariant subgroups is `φ`-invariant. -/
theorem IsAutInvariant.inf {φ : A →* MulAut Q} {H K : Subgroup Q}
    (hH : H.IsAutInvariant φ) (hK : K.IsAutInvariant φ) : (H ⊓ K).IsAutInvariant φ :=
  isAutInvariant_iff_forall_mem.mpr fun a _ hx ↦ ⟨hH.apply_mem a hx.1, hK.apply_mem a hx.2⟩

/-- Every characteristic subgroup of $Q$ is invariant under any $\varphi : A \to_* \mathrm{Aut}(Q)$.
-/
theorem isAutInvariant_of_characteristic (φ : A →* MulAut Q) (H : Subgroup Q)
    [H.Characteristic] : H.IsAutInvariant φ := fun a ↦ by
  have hchar := characteristic_iff_map_eq.mp ‹H.Characteristic› (φ a)
  rw [MulEquiv.toMonoidHom_eq_coe] at hchar
  exact hchar.le

/-- The Frattini subgroup `frattini Q` is invariant under every automorphism action. -/
theorem isAutInvariant_frattini (φ : A →* MulAut Q) : (frattini Q).IsAutInvariant φ :=
  isAutInvariant_of_characteristic φ (frattini Q)

/-- The commutator subgroup `commutator Q` is invariant under every automorphism action. -/
theorem isAutInvariant_commutator (φ : A →* MulAut Q) : (_root_.commutator Q).IsAutInvariant φ :=
  isAutInvariant_of_characteristic φ (_root_.commutator Q)

/-- The center `Subgroup.center Q` is invariant under every automorphism action. -/
theorem isAutInvariant_center (φ : A →* MulAut Q) : (Subgroup.center Q).IsAutInvariant φ :=
  isAutInvariant_of_characteristic φ (Subgroup.center Q)

/-- If $H \le Q$ is `φ`-invariant, then so is `H.ohm p k`. -/
theorem IsAutInvariant.ohm {φ : A →* MulAut Q} {H : Subgroup Q}
    (hH : H.IsAutInvariant φ) (p k : ℕ) : (H.ohm p k).IsAutInvariant φ := fun a ↦ by
  rw [map_coe_equiv_ohm]; exact ohm_mono (hH a)

/-- If $H \le Q$ is `φ`-invariant, then so is `H.agemo p k`. -/
theorem IsAutInvariant.agemo {φ : A →* MulAut Q} {H : Subgroup Q}
    (hH : H.IsAutInvariant φ) (p k : ℕ) : (H.agemo p k).IsAutInvariant φ := fun a ↦ by
  rw [map_agemo]; exact agemo_mono (hH a)

/-- `(⊤ : Subgroup Q).ohm p k` is invariant under every automorphism action. -/
theorem isAutInvariant_top_ohm (φ : A →* MulAut Q) (p k : ℕ) :
    ((⊤ : Subgroup Q).ohm p k).IsAutInvariant φ :=
  (isAutInvariant_top φ).ohm p k

/-- `(⊤ : Subgroup Q).agemo p k` is invariant under every automorphism action. -/
theorem isAutInvariant_top_agemo (φ : A →* MulAut Q) (p k : ℕ) :
    ((⊤ : Subgroup Q).agemo p k).IsAutInvariant φ :=
  (isAutInvariant_top φ).agemo p k

/-- Pushing a `φ`-invariant subgroup forward to $Q / N$ ($N$ characteristic) yields an invariant
subgroup for `(MulAut.mapQuotient N).comp φ`. -/
theorem IsAutInvariant.map_mk' {φ : A →* MulAut Q} {H : Subgroup Q}
    (hH : H.IsAutInvariant φ) (N : Subgroup Q) [N.Characteristic] :
    (H.map (QuotientGroup.mk' N)).IsAutInvariant ((MulAut.mapQuotient N).comp φ) := by
  rw [isAutInvariant_iff_forall_mem]
  rintro a _ ⟨x, hx, rfl⟩
  change MulAut.mapQuotient N (φ a) (x : Q ⧸ N) ∈ H.map (QuotientGroup.mk' N)
  rw [MulAut.mapQuotient_mk]
  exact mem_map_of_mem (QuotientGroup.mk' N) (hH.apply_mem a hx)

/-- Pulling a subgroup $K \le Q / N$ ($N$ characteristic) back along `QuotientGroup.mk' N` is
`φ`-invariant if and only if $K$ is invariant under `(MulAut.mapQuotient N).comp φ`. -/
theorem isAutInvariant_comap_mk'_iff {φ : A →* MulAut Q} {N : Subgroup Q} [N.Characteristic]
    {K : Subgroup (Q ⧸ N)} :
    (K.comap (QuotientGroup.mk' N)).IsAutInvariant φ ↔
      K.IsAutInvariant ((MulAut.mapQuotient N).comp φ) := by
  simp only [isAutInvariant_iff_forall_mem, mem_comap, QuotientGroup.mk'_apply,
    MonoidHom.comp_apply]
  refine ⟨fun h a q hq ↦ ?_, fun h a x hx ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAut.mapQuotient_mk]; exact h a x hq
  · have hq := h a (x : Q ⧸ N) hx
    rwa [MulAut.mapQuotient_mk] at hq

/-- A subgroup $H \le Q$ is centralized by $\varphi : A \to_* \mathrm{Aut}(Q)$ if $\varphi(a)$ fixes
every element of $H$ pointwise for all $a \in A$. -/
def IsAutCentralized (φ : A →* MulAut Q) (H : Subgroup Q) : Prop :=
  ∀ a : A, ∀ x ∈ H, φ a x = x

/-- Definitional unfolding of `Subgroup.IsAutCentralized`. -/
theorem isAutCentralized_def (φ : A →* MulAut Q) (H : Subgroup Q) :
    H.IsAutCentralized φ = ∀ a : A, ∀ x ∈ H, φ a x = x := (rfl)

/-- Pointwise fixed-point characterization of `Subgroup.IsAutCentralized`. -/
theorem isAutCentralized_iff {φ : A →* MulAut Q} {H : Subgroup Q} :
    H.IsAutCentralized φ ↔ ∀ a : A, ∀ x ∈ H, φ a x = x := Iff.rfl

/-- Every `φ`-centralized subgroup is `φ`-invariant. -/
theorem IsAutCentralized.isAutInvariant {φ : A →* MulAut Q} {H : Subgroup Q}
    (h : H.IsAutCentralized φ) : H.IsAutInvariant φ :=
  isAutInvariant_iff_forall_mem.mpr fun a x hx ↦ by rw [h a x hx]; exact hx

/-- The trivial subgroup `⊥` is centralized by every automorphism action. -/
theorem isAutCentralized_bot (φ : A →* MulAut Q) : (⊥ : Subgroup Q).IsAutCentralized φ :=
  fun a _ hx ↦ by rw [mem_bot.mp hx, map_one]

/-- The whole group `⊤` is centralized by `φ` if and only if `φ = 1`. -/
theorem isAutCentralized_top_iff {φ : A →* MulAut Q} :
    (⊤ : Subgroup Q).IsAutCentralized φ ↔ φ = 1 :=
  ⟨fun h ↦ MonoidHom.ext fun a ↦ MulEquiv.ext fun x ↦ h a x (mem_top x),
    fun h a x _ ↦ by rw [h]; rfl⟩

/-- `Subgroup.IsAutCentralized` is downward closed with respect to subgroup inclusion. -/
theorem IsAutCentralized.mono {φ : A →* MulAut Q} {H K : Subgroup Q}
    (hle : H ≤ K) (hK : K.IsAutCentralized φ) : H.IsAutCentralized φ :=
  fun a x hx ↦ hK a x (hle hx)

/-- The join `H ⊔ K` of two `φ`-centralized subgroups is `φ`-centralized. -/
theorem IsAutCentralized.sup {φ : A →* MulAut Q} {H K : Subgroup Q}
    (hH : H.IsAutCentralized φ) (hK : K.IsAutCentralized φ) : (H ⊔ K).IsAutCentralized φ := by
  let F : Subgroup Q :=
    { carrier := {x : Q | ∀ a : A, φ a x = x}
      one_mem' := fun a ↦ map_one (φ a)
      mul_mem' := fun {x y} hx hy a ↦ by rw [map_mul, hx a, hy a]
      inv_mem' := fun {x} hx a ↦ by rw [map_inv, hx a] }
  have hle : H ⊔ K ≤ F := sup_le (fun x hx a ↦ hH a x hx) (fun x hx a ↦ hK a x hx)
  exact fun a x hx ↦ hle hx a

/-- Pushing a `φ`-centralized subgroup forward to $Q / N$ ($N$ characteristic) yields a centralized
subgroup for `(MulAut.mapQuotient N).comp φ`. -/
theorem IsAutCentralized.map_mk' {φ : A →* MulAut Q} {H : Subgroup Q}
    (hH : H.IsAutCentralized φ) (N : Subgroup Q) [N.Characteristic] :
    (H.map (QuotientGroup.mk' N)).IsAutCentralized ((MulAut.mapQuotient N).comp φ) := by
  rintro a _ ⟨x, hx, rfl⟩
  change MulAut.mapQuotient N (φ a) (x : Q ⧸ N) = (x : Q ⧸ N)
  rw [MulAut.mapQuotient_mk, hH a x hx]

/-- An automorphism action $\varphi : A \to_* \mathrm{Aut}(Q)$ is irreducible if $Q$ is nontrivial
and $Q$ has no proper nontrivial $A$-invariant subgroups. -/
def IsIrreducibleAutAction (φ : A →* MulAut Q) : Prop :=
  Nontrivial Q ∧ ∀ H : Subgroup Q, H.IsAutInvariant φ → H = ⊥ ∨ H = ⊤

/-- Definitional unfolding of `Subgroup.IsIrreducibleAutAction`. -/
theorem isIrreducibleAutAction_def (φ : A →* MulAut Q) :
    IsIrreducibleAutAction φ =
      (Nontrivial Q ∧ ∀ H : Subgroup Q, H.IsAutInvariant φ → H = ⊥ ∨ H = ⊤) := (rfl)

/-- Characterization of `Subgroup.IsIrreducibleAutAction`. -/
theorem isIrreducibleAutAction_iff {φ : A →* MulAut Q} :
    IsIrreducibleAutAction φ ↔
      Nontrivial Q ∧ ∀ H : Subgroup Q, H.IsAutInvariant φ → H = ⊥ ∨ H = ⊤ := Iff.rfl

/-- If `φ` is an irreducible automorphism action on $Q$, then $Q$ is nontrivial. -/
theorem IsIrreducibleAutAction.nontrivial {φ : A →* MulAut Q}
    (h : IsIrreducibleAutAction φ) : Nontrivial Q := h.1

/-- Under an irreducible automorphism action `φ`, every `φ`-invariant subgroup is `⊥` or `⊤`. -/
theorem IsIrreducibleAutAction.eq_bot_or_eq_top {φ : A →* MulAut Q}
    (h : IsIrreducibleAutAction φ) {H : Subgroup Q} (hH : H.IsAutInvariant φ) :
    H = ⊥ ∨ H = ⊤ := h.2 H hH

/-- `Subgroup.IsIrreducibleAutAction` transfers along a group isomorphism `e : Q ≃* Q'`. -/
theorem IsIrreducibleAutAction.of_mulEquiv {Q' : Type*} [Group Q'] {φ : A →* MulAut Q}
    (h : IsIrreducibleAutAction φ) (e : Q ≃* Q') :
    IsIrreducibleAutAction ((MulAut.congr e).toMonoidHom.comp φ) := by
  obtain ⟨x₀, y₀, hxy₀⟩ := h.1
  refine ⟨⟨⟨e x₀, e y₀, e.injective.ne hxy₀⟩⟩, fun K hK ↦ ?_⟩
  let H : Subgroup Q := K.comap (e : Q →* Q')
  have hH : H.IsAutInvariant φ := isAutInvariant_iff_forall_mem.mpr fun a x hx ↦ by
    have hmem := hK.apply_mem a (x := e x) hx
    simpa [H, mem_comap, MulAut.congr_apply] using hmem
  rcases h.eq_bot_or_eq_top hH with hbot | htop
  · left
    rw [← map_comap_eq_self_of_surjective (f := (e : Q →* Q')) e.surjective K,
      show K.comap (e : Q →* Q') = ⊥ from hbot, map_bot]
  · right
    rw [← map_comap_eq_self_of_surjective (f := (e : Q →* Q')) e.surjective K,
      show K.comap (e : Q →* Q') = ⊤ from htop, map_top_of_surjective _ e.surjective]

/-- Group isomorphisms preserve `Subgroup.IsIrreducibleAutAction` via `MulAut.congr`. -/
theorem isIrreducibleAutAction_congr {Q' : Type*} [Group Q'] (e : Q ≃* Q')
    (φ : A →* MulAut Q) :
    IsIrreducibleAutAction ((MulAut.congr e).toMonoidHom.comp φ) ↔ IsIrreducibleAutAction φ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_mulEquiv e⟩
  have h' := h.of_mulEquiv e.symm
  have heq : (MulAut.congr e.symm).toMonoidHom.comp ((MulAut.congr e).toMonoidHom.comp φ) = φ := by
    ext a x; simp
  rwa [heq] at h'

/-- Equal characteristic subgroups induce equivalent irreducibility predicates via
`MulAut.mapQuotient`. -/
theorem IsIrreducibleAutAction.mapQuotient_congr {φ : A →* MulAut Q}
    {N₁ N₂ : Subgroup Q} [N₁.Characteristic] [N₂.Characteristic] (hN : N₁ = N₂)
    (hirr : IsIrreducibleAutAction ((MulAut.mapQuotient N₁).comp φ)) :
    IsIrreducibleAutAction ((MulAut.mapQuotient N₂).comp φ) := by
  cases hN
  exact hirr

end AutPredicatesMonoid

section AutPredicatesGroup

variable {Q A : Type*} [Group Q] [Group A]

/-- For a group action $\varphi : A \to_* \mathrm{Aut}(Q)$, an `φ`-invariant subgroup is also closed
under `(φ a).symm`. -/
theorem IsAutInvariant.symm_apply_mem {φ : A →* MulAut Q} {H : Subgroup Q}
    (h : H.IsAutInvariant φ) (a : A) {x : Q} (hx : x ∈ H) : (φ a).symm x ∈ H := by
  have ha : (φ a).symm = φ a⁻¹ := by rw [← MulAut.inv_def, map_inv]
  rw [ha]; exact h.apply_mem a⁻¹ hx

/-- Under a group action $\varphi : A \to_* \mathrm{Aut}(Q)$, `φ a x ∈ H ↔ x ∈ H` for every
`φ`-invariant subgroup $H$. -/
theorem IsAutInvariant.apply_mem_iff {φ : A →* MulAut Q} {H : Subgroup Q}
    (h : H.IsAutInvariant φ) (a : A) {x : Q} : φ a x ∈ H ↔ x ∈ H :=
  ⟨fun hx ↦ by simpa using h.symm_apply_mem a hx, h.apply_mem a⟩

/-- Under a group action $\varphi : A \to_* \mathrm{Aut}(Q)$, an `φ`-invariant subgroup satisfies
`H.map (φ a : Q →* Q) = H` for every `a : A`. -/
theorem IsAutInvariant.map_eq {φ : A →* MulAut Q} {H : Subgroup Q}
    (h : H.IsAutInvariant φ) (a : A) : H.map (φ a : Q →* Q) = H :=
  le_antisymm (h a) fun x hx ↦ ⟨(φ a).symm x, h.symm_apply_mem a hx, (φ a).apply_symm_apply x⟩

end AutPredicatesGroup

/-! ### 2. Coprime agemo-ohm rigidity and general non-triviality consequences -/

section AgemoOhmRigidity

/-- **Coprime agemo-ohm rigidity on commutative groups**: if a group $A$ acts by
automorphisms on a commutative group $M$ with $\gcd(|A|, q) = 1$, centralizing both
$\mho_1(q, M)$ and $\Omega_1(q, M)$, then the action of $A$ on $M$ is trivial. -/
theorem eq_one_of_coprime_aut_centralizes_agemo_and_ohm {q : ℕ} {M A : Type*}
    [Group M] [IsMulCommutative M] [Group A] {ψ : A →* MulAut M}
    (hcop : Nat.Coprime (Nat.card A) q)
    (hagemo : ((⊤ : Subgroup M).agemo q 1).IsAutCentralized ψ)
    (hohm : ((⊤ : Subgroup M).ohm q 1).IsAutCentralized ψ) : ψ = 1 := by
  open scoped IsMulCommutative in
  refine isAutCentralized_top_iff.mp fun a x _ ↦ ?_
  let d : M := ψ a x * x⁻¹
  have hd_pow : d ^ q = 1 := by
    have hxq : x ^ q ∈ (⊤ : Subgroup M).agemo q 1 := by
      simpa only [pow_one] using pow_mem_agemo (p := q) (k := 1) (mem_top x)
    calc d ^ q = (ψ a x) ^ q * (x⁻¹) ^ q := mul_pow (ψ a x) x⁻¹ q
      _ = ψ a (x ^ q) * (x ^ q)⁻¹ := by rw [← map_pow, inv_pow]
      _ = x ^ q * (x ^ q)⁻¹ := by rw [hagemo a (x ^ q) hxq]
      _ = 1 := mul_inv_cancel (x ^ q)
  have hd_ohm : d ∈ (⊤ : Subgroup M).ohm q 1 :=
    mem_ohm_of_pow_eq_one (mem_top d) (by rw [pow_one]; exact hd_pow)
  have hd_fix : ψ a d = d := hohm a d hd_ohm
  have hiter : ∀ k : ℕ, ((ψ a) ^ k) x = d ^ k * x := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc ((ψ a) ^ (k + 1)) x = ψ a (((ψ a) ^ k) x) := by rw [pow_succ', MulAut.mul_apply]
        _ = ψ a (d ^ k * x) := by rw [ih]
        _ = (ψ a d) ^ k * ψ a x := by rw [map_mul, map_pow]
        _ = d ^ k * (d * x) := by rw [hd_fix]; simp [d]
        _ = d ^ (k + 1) * x := by rw [← mul_assoc, ← pow_succ]
  have hcard : ((ψ a) ^ Nat.card A) x = x := by
    rw [← map_pow, pow_card_eq_one', map_one, MulAut.one_apply]
  have hd_card : d ^ Nat.card A = 1 :=
    mul_right_cancel ((hiter (Nat.card A)).symm.trans (hcard.trans (one_mul x).symm))
  have hd_ord : orderOf d = 1 := Nat.dvd_one.mp
    (hcop ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd_card) (orderOf_dvd_of_pow_eq_one hd_pow))
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp hd_ord)

/-- Any group $Q$ admitting a non-identity homomorphism $\varphi : A \to_* \mathrm{Aut}(Q)$ is
nontrivial. -/
theorem nontrivial_of_aut_ne_one {Q A : Type*} [Group Q] [Monoid A] {φ : A →* MulAut Q}
    (hnt : φ ≠ 1) : Nontrivial Q := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  exact hnt (MonoidHom.ext fun _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _)

/-- In a finite group $Q$ admitting a non-identity automorphism action $\varphi \ne 1$, the
Frattini subgroup is strictly proper (`frattini Q < ⊤`). -/
theorem frattini_lt_top_of_aut_ne_one {Q A : Type*} [Group Q] [Finite Q] [Monoid A]
    {φ : A →* MulAut Q} (hnt : φ ≠ 1) : frattini Q < ⊤ := by
  have : Nontrivial Q := nontrivial_of_aut_ne_one hnt
  refine lt_of_le_of_ne le_top fun htop ↦ bot_ne_top (α := Subgroup Q) ?_
  exact frattini_nongenerating (by rw [bot_sup_eq, htop])

/-- If $\varphi \ne 1$ on a finite group $Q$ centralizes every proper $\varphi$-invariant subgroup,
then $\varphi$ centralizes `frattini Q`. -/
theorem isAutCentralized_frattini_of_aut_centralizes_proper {Q A : Type*} [Group Q] [Finite Q]
    [Monoid A] {φ : A →* MulAut Q} (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    (frattini Q).IsAutCentralized φ :=
  hproper (frattini Q) (frattini_lt_top_of_aut_ne_one hnt) (isAutInvariant_frattini φ)

end AgemoOhmRigidity

end Subgroup

/-! ### 3. P. Hall's theorem on minimal coprime automorphism groups of finite $p$-groups -/

namespace IsPGroup

section HallMaschke

private lemma exists_isCompl_invariant_subspace {K V A : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Group A] [Finite A] (ρ : A →* (V ≃ₗ[K] V)) (hcard : (Nat.card A : K) ≠ 0)
    (W : Submodule K V) (hW : ∀ a : A, ∀ w ∈ W, ρ a w ∈ W) :
    ∃ W' : Submodule K V, IsCompl W W' ∧ ∀ a : A, ∀ w' ∈ W', ρ a w' ∈ W' := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W
  let p₀ : V →ₗ[K] V := W.subtype.comp (LinearMap.ofIsCompl hWU LinearMap.id 0)
  have hp₀_mem : ∀ v : V, p₀ v ∈ W := fun v ↦ (LinearMap.ofIsCompl hWU LinearMap.id 0 v).property
  have hp₀_id : ∀ w ∈ W, p₀ w = w := fun w hw ↦ by
    simpa [p₀] using congrArg Subtype.val
      (LinearMap.ofIsCompl_apply_left hWU (φ := LinearMap.id) (ψ := (0 : U →ₗ[K] W)) ⟨w, hw⟩)
  let c : K := (Nat.card A : K)⁻¹
  let P : V →ₗ[K] V := c • ∑ a : A, (ρ a).toLinearMap.comp (p₀.comp (ρ a⁻¹).toLinearMap)
  have hP_eval : ∀ v : V, P v = c • ∑ a : A, ρ a (p₀ (ρ a⁻¹ v)) := fun v ↦ by
    simp [P, LinearMap.sum_apply]
  have hP_mem : ∀ v : V, P v ∈ W := fun v ↦ by
    rw [hP_eval]
    exact W.smul_mem c (Submodule.sum_mem W fun a _ ↦ hW a _ (hp₀_mem (ρ a⁻¹ v)))
  have hP_id : ∀ w ∈ W, P w = w := fun w hw ↦ by
    rw [hP_eval]
    have hterm : ∀ a : A, ρ a (p₀ (ρ a⁻¹ w)) = w := fun a ↦ by
      rw [hp₀_id (ρ a⁻¹ w) (hW a⁻¹ w hw), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
        map_one]
      rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, c, inv_mul_cancel₀ hcard, one_smul]
  have hP_equiv : ∀ (b : A) (v : V), P (ρ b v) = ρ b (P v) := fun b v ↦ by
    rw [hP_eval, hP_eval, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun a ↦ ?_
    change ρ a (p₀ ((ρ a⁻¹) (ρ b v))) = ρ b (ρ (b⁻¹ * a) (p₀ (ρ (b⁻¹ * a)⁻¹ v)))
    have h1 : (ρ a⁻¹) (ρ b v) = ρ (b⁻¹ * a)⁻¹ v := by
      rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    have h2 : ρ a (p₀ (ρ (b⁻¹ * a)⁻¹ v)) = ρ b (ρ (b⁻¹ * a) (p₀ (ρ (b⁻¹ * a)⁻¹ v))) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
    rw [h1, h2]
  refine ⟨LinearMap.ker P, ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun v ⟨hvW, hvK⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun v _ ↦ ?_)⟩, fun b v hv ↦ ?_⟩
  · exact (Submodule.mem_bot K).mpr ((hP_id v hvW).symm.trans hvK)
  · have hsub : v - P v ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub, hP_id (P v) (hP_mem v), sub_self]
    rw [show v = P v + (v - P v) by abel]
    exact Submodule.add_mem_sup (hP_mem v) hsub
  · rw [LinearMap.mem_ker] at hv ⊢
    rw [hP_equiv, hv, map_zero]

private lemma exists_isCompl_isAutInvariant_zmod {q : ℕ} [Fact q.Prime] {G A : Type*}
    [CommGroup G] [Module (ZMod q) (Additive G)] [Group A] [Finite A]
    (φ : A →* MulAut G) (hcop : Nat.Coprime (Nat.card A) q) {W₀ : Subgroup G}
    (hW₀ : W₀.IsAutInvariant φ) :
    ∃ W₀' : Subgroup G, W₀ ⊔ W₀' = ⊤ ∧ W₀ ⊓ W₀' = ⊥ ∧ W₀'.IsAutInvariant φ := by
  have hq : q.Prime := Fact.out
  have hcard_ne : (Nat.card A : ZMod q) ≠ 0 := fun h0 ↦
    (hq.coprime_iff_not_dvd.mp hcop.symm) ((ZMod.natCast_eq_zero_iff (Nat.card A) q).mp h0)
  let ρ : A →* (Additive G ≃ₗ[ZMod q] Additive G) :=
    (TauCeti.mulAutEquivZModLinearEquiv q G).toMonoidHom.comp φ
  let W : Submodule (ZMod q) (Additive G) :=
    { Subgroup.toAddSubgroup W₀ with
      smul_mem' := fun c v hv ↦ by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact (Subgroup.toAddSubgroup W₀).nsmul_mem hv c.val }
  have hW_inv : ∀ a : A, ∀ w ∈ W, ρ a w ∈ W := fun a w hw ↦ by
    change (ρ a w).toMul ∈ W₀
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, TauCeti.mulAutEquivZModLinearEquiv_apply,
      toMul_ofMul]
    exact hW₀.apply_mem a hw
  obtain ⟨W', hWW', hW'_inv⟩ := exists_isCompl_invariant_subspace ρ hcard_ne W hW_inv
  let W₀' : Subgroup G :=
    { carrier := {x : G | Additive.ofMul x ∈ W'}
      one_mem' := W'.zero_mem
      mul_mem' := fun {a b} ha hb ↦ by
        change Additive.ofMul (a * b) ∈ W'
        rw [ofMul_mul]; exact W'.add_mem ha hb
      inv_mem' := fun {a} ha ↦ by
        change Additive.ofMul a⁻¹ ∈ W'
        rw [ofMul_inv]; exact W'.neg_mem ha }
  have hsup : W₀ ⊔ W₀' = ⊤ := (Subgroup.eq_top_iff' _).mpr fun x ↦ by
    have hmem : Additive.ofMul x ∈ W ⊔ W' := hWW'.sup_eq_top.symm ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    have hx : x = u.toMul * v.toMul := by
      rw [← toMul_add, huv, toMul_ofMul]
    have hv' : v.toMul ∈ W₀' := by
      change Additive.ofMul v.toMul ∈ W'
      rwa [ofMul_toMul]
    exact hx ▸ Subgroup.mul_mem_sup hu hv'
  have hinf : W₀ ⊓ W₀' = ⊥ := eq_bot_iff.mpr fun x ⟨hxW₀, hxW₀'⟩ ↦ by
    have hmem : Additive.ofMul x ∈ W ⊓ W' := ⟨hxW₀, hxW₀'⟩
    rw [hWW'.inf_eq_bot, Submodule.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Additive.ofMul.injective hmem)
  refine ⟨W₀', hsup, hinf, Subgroup.isAutInvariant_iff_forall_mem.mpr fun a x hx ↦ ?_⟩
  change Additive.ofMul (φ a x) ∈ W'
  have hmem := hW'_inv a (Additive.ofMul x) hx
  simpa [ρ, TauCeti.mulAutEquivZModLinearEquiv_apply] using hmem

private lemma exists_isCompl_isAutInvariant_of_pow_eq_one {q : ℕ} [Fact q.Prime] {G A : Type*}
    [CommGroup G] [Group A] [Finite A] (hpow : ∀ x : G, x ^ q = 1)
    (φ : A →* MulAut G) (hcop : Nat.Coprime (Nat.card A) q) {W₀ : Subgroup G}
    (hW₀ : W₀.IsAutInvariant φ) :
    ∃ W₀' : Subgroup G, W₀ ⊔ W₀' = ⊤ ∧ W₀ ⊓ W₀' = ⊥ ∧ W₀'.IsAutInvariant φ := by
  let modG : Module (ZMod q) (Additive G) := AddCommGroup.zmodModule fun v ↦ by
    rw [← ofMul_toMul v, ← ofMul_pow, hpow, ofMul_one]
  exact @exists_isCompl_isAutInvariant_zmod q _ G A _ modG _ _ φ hcop W₀ hW₀

end HallMaschke

section HallCommutatorCentralized

/-- In a finite $q$-group $Q$ ($q$ prime), if $\varphi \ne 1$ centralizes every proper
$\varphi$-invariant subgroup, then $\varphi$ centralizes `commutator Q`. -/
theorem isAutCentralized_commutator_of_aut_centralizes_proper {q : ℕ} (hq : q.Prime)
    {Q A : Type*} [Group Q] [Finite Q] [Monoid A] (hQ : IsPGroup q Q) {φ : A →* MulAut Q}
    (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    (commutator Q).IsAutCentralized φ :=
  have : Fact q.Prime := ⟨hq⟩
  (Subgroup.isAutCentralized_frattini_of_aut_centralizes_proper hnt hproper).mono
    hQ.commutator_le_frattini

end HallCommutatorCentralized

section HallFrattiniFaithful

/-- **Faithfulness of coprime actions on the Frattini quotient**: if a group $A$ with
$\gcd(|A|, q) = 1$ ($q$ prime) acts nontrivially (`φ ≠ 1`) on a finite $q$-group $Q$, then the
induced action `(MulAut.mapQuotient (frattini Q)).comp φ` on $Q / \Phi(Q)$ is nontrivial. -/
theorem mapQuotient_frattini_comp_ne_one_of_coprime {q : ℕ} (hq : q.Prime)
    {Q A : Type*} [Group Q] [Finite Q] [Group A] (hQ : IsPGroup q Q)
    {φ : A →* MulAut Q} (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1) :
    (MulAut.mapQuotient (frattini Q)).comp φ ≠ 1 := by
  have : Fact q.Prime := ⟨hq⟩
  intro htriv
  obtain ⟨a, ha⟩ : ∃ a : A, φ a ≠ 1 := by
    by_contra hall; push Not at hall
    exact hnt (MonoidHom.ext hall)
  have hker : φ a ∈ (MulAut.mapQuotient (frattini Q)).ker :=
    MonoidHom.mem_ker.mpr (DFunLike.congr_fun htriv a)
  have hdvd : orderOf (φ a) ∣ Nat.card A :=
    (orderOf_map_dvd φ a).trans (orderOf_dvd_natCard a)
  exact ha (hQ.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime hker (hcop.coprime_dvd_left hdvd))

/-- **Equality $\Phi(Q) = [Q, Q]$ under minimal coprime action**: if a group $A$ with
$\gcd(|A|, q) = 1$ ($q$ prime) acts nontrivially on a finite $q$-group $Q$ and centralizes every
proper $A$-invariant subgroup of $Q$, then $\Phi(Q) = [Q, Q]$. -/
theorem frattini_eq_commutator_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) {Q A : Type*} [Group Q] [Finite Q] [Group A] (hQ : IsPGroup q Q)
    {φ : A →* MulAut Q} (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    frattini Q = commutator Q := by
  have : Fact q.Prime := ⟨hq⟩
  have hfrat_cent := Subgroup.isAutCentralized_frattini_of_aut_centralizes_proper hnt hproper
  by_cases hcommQ : IsMulCommutative Q
  · have hohm_top : (⊤ : Subgroup Q).ohm q 1 = ⊤ := by
      by_contra hne_top
      have hlt : (⊤ : Subgroup Q).ohm q 1 < ⊤ := lt_of_le_of_ne le_top hne_top
      have hohm_cent := hproper _ hlt (Subgroup.isAutInvariant_top_ohm φ q 1)
      have hagemo_cent : ((⊤ : Subgroup Q).agemo q 1).IsAutCentralized φ :=
        hQ.frattini_eq_top_agemo_one ▸ hfrat_cent
      exact hnt (Subgroup.eq_one_of_coprime_aut_centralizes_agemo_and_ohm hcop hagemo_cent
        hohm_cent)
    have hpow : ∀ x : Q, x ^ q = 1 := fun x ↦ by
      have hx : x ∈ (⊤ : Subgroup Q).ohm q 1 := hohm_top.symm ▸ Subgroup.mem_top x
      simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp hx
    exact (hQ.frattini_eq_bot_iff.mpr ⟨hcommQ, hpow⟩).trans
      (le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id Q))).symm
  · refine le_antisymm ?_ hQ.commutator_le_frattini
    by_contra hnot_le
    let Qab := Q ⧸ commutator Q
    let π_ab := QuotientGroup.mk' (commutator Q)
    have hπ_surj : Function.Surjective π_ab := QuotientGroup.mk'_surjective (commutator Q)
    have : IsMulCommutative Qab :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := commutator Q)).mpr le_rfl
    let ψ : A →* MulAut Qab := (MulAut.mapQuotient (commutator Q)).comp φ
    have hagemo_eq : ((⊤ : Subgroup Q).agemo q 1).map π_ab = (⊤ : Subgroup Qab).agemo q 1 := by
      rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective π_ab hπ_surj]
    have hagemo_cent : ((⊤ : Subgroup Qab).agemo q 1).IsAutCentralized ψ := by
      rw [← hagemo_eq]
      exact (hfrat_cent.mono hQ.top_agemo_one_le_frattini).map_mk' (commutator Q)
    have hohm_lt : (⊤ : Subgroup Qab).ohm q 1 < ⊤ := by
      refine lt_of_le_of_ne le_top fun htop ↦ hnot_le ?_
      refine hQ.frattini_le_iff.mpr ⟨inferInstance, fun u ↦ ?_⟩
      have hu : u ∈ (⊤ : Subgroup Qab).ohm q 1 := htop.symm ▸ Subgroup.mem_top u
      simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp hu
    let H := ((⊤ : Subgroup Qab).ohm q 1).comap π_ab
    have hH_lt : H < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hohm_lt.ne <| by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj ((⊤ : Subgroup Qab).ohm q 1),
        show ((⊤ : Subgroup Qab).ohm q 1).comap π_ab = ⊤ from htop,
        Subgroup.map_top_of_surjective π_ab hπ_surj]
    have hH_inv : H.IsAutInvariant φ :=
      Subgroup.isAutInvariant_comap_mk'_iff.mpr (Subgroup.isAutInvariant_top_ohm ψ q 1)
    have hohm_cent : ((⊤ : Subgroup Qab).ohm q 1).IsAutCentralized ψ := by
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj ((⊤ : Subgroup Qab).ohm q 1)]
      exact (hproper H hH_lt hH_inv).map_mk' (commutator Q)
    have hψ_one : ψ = 1 :=
      Subgroup.eq_one_of_coprime_aut_centralizes_agemo_and_ohm hcop hagemo_cent hohm_cent
    apply hQ.mapQuotient_frattini_comp_ne_one_of_coprime hq hcop hnt
    refine MonoidHom.ext fun a ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.one_apply, ← MonoidHom.mem_ker,
      MulAut.mem_ker_mapQuotient_iff]
    intro x
    have hab : MulAut.mapQuotient (commutator Q) (φ a) (x : Qab) = (x : Qab) :=
      DFunLike.congr_fun (DFunLike.congr_fun hψ_one a) (x : Qab)
    rw [MulAut.mapQuotient_mk, eq_comm, QuotientGroup.eq] at hab
    exact (QuotientGroup.eq.mpr (hQ.commutator_le_frattini hab)).symm

end HallFrattiniFaithful

section HallCoprimeCritical

variable {Q A : Type*} [Group Q] [Finite Q] [Group A] [Finite A]

/-- **Irreducibility on the Frattini quotient**: if a finite group $A$ with $\gcd(|A|, q) = 1$
($q$ prime) acts nontrivially on a finite $q$-group $Q$ and centralizes every proper
$A$-invariant subgroup of $Q$, then $A$ acts irreducibly on $Q / \Phi(Q)$. -/
theorem isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    Subgroup.IsIrreducibleAutAction ((MulAut.mapQuotient (frattini Q)).comp φ) := by
  have hfact : Fact q.Prime := ⟨hq⟩
  let Qbar := Q ⧸ frattini Q
  let φbar := (MulAut.mapQuotient (frattini Q)).comp φ
  have hφbar_ne : φbar ≠ 1 := hQ.mapQuotient_frattini_comp_ne_one_of_coprime hq hcop hnt
  refine ⟨Subgroup.nontrivial_of_aut_ne_one hφbar_ne, fun W₀ hW₀ ↦ ?_⟩
  by_contra hproperW₀
  push Not at hproperW₀
  obtain ⟨hW₀_ne_bot, hW₀_ne_top⟩ := hproperW₀
  let cgQbar : CommGroup Qbar :=
    { mul_comm := have := hQ.isMulCommutative_quotient_frattini; mul_comm' }
  obtain ⟨W₀', hsup_top, hinf_bot, hW₀'_inv⟩ :=
    @exists_isCompl_isAutInvariant_of_pow_eq_one q hfact Qbar A cgQbar _ _
      hQ.quotient_frattini_pow_eq_one φbar hcop W₀ hW₀
  have hW₀'_ne_top : W₀' ≠ ⊤ := fun htop ↦ hW₀_ne_bot (by rw [← inf_top_eq W₀, ← htop, hinf_bot])
  let π := QuotientGroup.mk' (frattini Q)
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective (frattini Q)
  let H₁ := W₀.comap π
  let H₂ := W₀'.comap π
  have hH₁_lt : H₁ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hW₀_ne_top <| by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj W₀,
      show W₀.comap π = ⊤ from htop, Subgroup.map_top_of_surjective π hπ_surj]
  have hH₂_lt : H₂ < ⊤ := lt_of_le_of_ne le_top fun htop ↦ hW₀'_ne_top <| by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ_surj W₀',
      show W₀'.comap π = ⊤ from htop, Subgroup.map_top_of_surjective π hπ_surj]
  have hH₁_cent := hproper H₁ hH₁_lt (Subgroup.isAutInvariant_comap_mk'_iff.mpr hW₀)
  have hH₂_cent := hproper H₂ hH₂_lt (Subgroup.isAutInvariant_comap_mk'_iff.mpr hW₀'_inv)
  have hH_sup : H₁ ⊔ H₂ = ⊤ := by
    have hmap : (H₁ ⊔ H₂).map π = ⊤ := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hπ_surj W₀,
        Subgroup.map_comap_eq_self_of_surjective hπ_surj W₀', hsup_top]
    have hcomap := congrArg (Subgroup.comap π) hmap
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
    exact frattini_nongenerating hcomap
  exact hnt (Subgroup.isAutCentralized_top_iff.mp (hH_sup ▸ hH₁_cent.sup hH₂_cent))

/-- **Equality $\Phi(Q) = Z(Q)$ in the non-abelian case**: if a finite group $A$ with
$\gcd(|A|, q) = 1$ ($q$ prime) acts nontrivially on a finite noncommutative $q$-group $Q$ and
centralizes every proper $A$-invariant subgroup of $Q$, then $\Phi(Q) = Z(Q)$. -/
theorem frattini_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) (hnc : ¬ IsMulCommutative Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    frattini Q = Subgroup.center Q := by
  have : Fact q.Prime := ⟨hq⟩
  have hfrat_cent := Subgroup.isAutCentralized_frattini_of_aut_centralizes_proper hnt hproper
  have hcomm_cent := hQ.isAutCentralized_commutator_of_aut_centralizes_proper hq hnt hproper
  have hirr :=
    hQ.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper hq hcop hnt
      hproper
  let S : Set Q := {g : Q | ∃ (a : A) (x : Q), x⁻¹ * φ a x = g}
  let K : Subgroup Q := Subgroup.normalClosure S
  have hK_inv : K.IsAutInvariant φ := fun b ↦ by
    rw [Subgroup.map_le_iff_le_comap]
    have : (K.comap (φ b : Q →* Q)).Normal :=
      ⟨fun y hy g ↦ by
        change φ b (g * y * g⁻¹) ∈ K
        have hyK : φ b y ∈ K := hy
        rw [map_mul, map_mul, map_inv]
        exact Subgroup.normalClosure_normal.conj_mem (φ b y) hyK (φ b g)⟩
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨a, x, rfl⟩
    change φ b (x⁻¹ * φ a x) ∈ K
    rw [map_mul, map_inv]
    have h1 : x⁻¹ * φ b x ∈ K := Subgroup.subset_normalClosure ⟨b, x, rfl⟩
    have h2 : x⁻¹ * φ (b * a) x ∈ K := Subgroup.subset_normalClosure ⟨b * a, x, rfl⟩
    have hid : (φ b x)⁻¹ * φ b (φ a x) = (x⁻¹ * φ b x)⁻¹ * (x⁻¹ * φ (b * a) x) := by
      rw [map_mul φ b a, MulAut.mul_apply]; group
    rw [hid]
    exact K.mul_mem (K.inv_mem h1) h2
  let π := QuotientGroup.mk' (frattini Q)
  have hK_not_le : ¬ K ≤ frattini Q := fun hle ↦
    hQ.mapQuotient_frattini_comp_ne_one_of_coprime hq hcop hnt <| by
      refine MonoidHom.ext fun a ↦ ?_
      rw [MonoidHom.comp_apply, MonoidHom.one_apply, ← MonoidHom.mem_ker,
        MulAut.mem_ker_mapQuotient_iff]
      intro x
      exact (QuotientGroup.eq.mpr (hle (Subgroup.subset_normalClosure ⟨a, x, rfl⟩))).symm
  have hK_top : K = ⊤ := by
    rcases hirr.eq_bot_or_eq_top (hK_inv.map_mk' (frattini Q)) with hbot | htop
    · exfalso; apply hK_not_le
      rw [← QuotientGroup.ker_mk' (frattini Q), ← Subgroup.map_eq_bot_iff]; exact hbot
    · have hcomap := congrArg (Subgroup.comap π) htop
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
      exact frattini_nongenerating hcomap
  let C : Subgroup Q := Subgroup.centralizer (frattini Q : Set Q)
  have : C.Normal :=
    ⟨fun c hc g ↦ Subgroup.mem_centralizer_iff.mpr fun z hz ↦ by
      have hz' : g⁻¹ * z * g ∈ frattini Q := by
        simpa [mul_assoc] using (inferInstance : (frattini Q).Normal).conj_mem z hz g⁻¹
      have hcomm := Subgroup.mem_centralizer_iff.mp hc (g⁻¹ * z * g) hz'
      calc z * (g * c * g⁻¹) = g * ((g⁻¹ * z * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * z * g)) * g⁻¹ := by rw [hcomm]
        _ = (g * c * g⁻¹) * z := by group⟩
  have hK_le_C : K ≤ C := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨a, x, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_
    have hz_fix : φ a z = z := hfrat_cent a z hz
    have hxz_mem : ⁅x, z⁆ ∈ commutator Q :=
      _root_.commutator_def Q ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top z)
    have hxz_fix : φ a ⁅x, z⁆ = ⁅x, z⁆ := hcomm_cent a ⁅x, z⁆ hxz_mem
    have hconj : φ a x * z * (φ a x)⁻¹ = x * z * x⁻¹ := by
      calc φ a x * z * (φ a x)⁻¹ = φ a (x * z * x⁻¹) := by
            rw [map_mul, map_mul, map_inv, hz_fix]
        _ = φ a (⁅x, z⁆ * z) := by congr 1; group
        _ = ⁅x, z⁆ * z := by rw [map_mul, hxz_fix, hz_fix]
        _ = x * z * x⁻¹ := by group
    calc z * (x⁻¹ * φ a x) = x⁻¹ * (x * z * x⁻¹) * φ a x := by group
      _ = x⁻¹ * (φ a x * z * (φ a x)⁻¹) * φ a x := by rw [← hconj]
      _ = (x⁻¹ * φ a x) * z := by group
  have hC_top : C = ⊤ := top_le_iff.mp (hK_top ▸ hK_le_C)
  have hfrat_le_Z : frattini Q ≤ Subgroup.center Q := fun z hz ↦
    Subgroup.mem_center_iff.mpr fun g ↦
      (Subgroup.mem_centralizer_iff.mp (hC_top.symm ▸ Subgroup.mem_top g : g ∈ C) z hz).symm
  have hZ_le_frat : Subgroup.center Q ≤ frattini Q := by
    rcases hirr.eq_bot_or_eq_top ((Subgroup.isAutInvariant_center φ).map_mk' (frattini Q)) with
      hbot | htop
    · rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot
    · exfalso
      have hcomap := congrArg (Subgroup.comap π) htop
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
      have hZ_top : Subgroup.center Q = ⊤ := frattini_nongenerating hcomap
      exact hnc ⟨⟨fun x y ↦ Subgroup.mem_center_iff.mp (hZ_top.symm ▸ Subgroup.mem_top y) x⟩⟩
  exact le_antisymm hfrat_le_Z hZ_le_frat

/-- **Equality $[Q, Q] = Z(Q)$ in the non-abelian case**: under the hypotheses of
`frattini_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper`, $[Q, Q] = Z(Q)$. -/
theorem commutator_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) (hnc : ¬ IsMulCommutative Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    commutator Q = Subgroup.center Q :=
  (hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper hq hcop hnt hproper).symm.trans
    (hQ.frattini_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper hq hnc hcop
      hnt hproper)

/-- **Hall's special $p$-group theorem for minimal coprime automorphism groups**: if a finite
group $A$ with $\gcd(|A|, q) = 1$ ($q$ prime) acts nontrivially on a finite $q$-group $Q$ and
centralizes every proper $A$-invariant subgroup of $Q$, then $Q$ is a special $q$-group. -/
theorem isSpecialPGroup_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    IsSpecialPGroup q Q := by
  have : Fact q.Prime := ⟨hq⟩
  have hfrat_eq_comm :=
    hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper hq hcop hnt hproper
  rw [isSpecialPGroup_iff]
  refine ⟨hQ, ?_⟩
  by_cases hcommQ : IsMulCommutative Q
  · left
    exact hQ.frattini_eq_bot_iff.mp (hfrat_eq_comm.trans
      (le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id Q))))
  · exact Or.inr ⟨hfrat_eq_comm,
      hQ.commutator_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper hq hcommQ
        hcop hnt hproper⟩

/-- Under the hypotheses of Hall's theorem, $A$ acts irreducibly on the abelianization
$Q / [Q, Q]$. -/
theorem isIrreducibleAutAction_mapQuotient_commutator_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    Subgroup.IsIrreducibleAutAction ((MulAut.mapQuotient (commutator Q)).comp φ) :=
  (hQ.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper hq hcop hnt
    hproper).mapQuotient_congr
      (hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper hq hcop hnt hproper)

/-- **Hall's theorem on minimal coprime automorphism groups (combined form)**: if a finite group
$A$ with $\gcd(|A|, q) = 1$ ($q$ prime) acts nontrivially on a finite $q$-group $Q$ and centralizes
every proper $A$-invariant subgroup of $Q$, then $Q$ is special, $\Phi(Q) = [Q, Q]$ is centralized
by $A$, and $A$ acts nontrivially and irreducibly on $Q / \Phi(Q) = Q / [Q, Q]$. -/
theorem special_and_irreducible_of_coprime_aut_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) {φ : A →* MulAut Q}
    (hcop : Nat.Coprime (Nat.card A) q) (hnt : φ ≠ 1)
    (hproper : ∀ H : Subgroup Q, H < ⊤ → H.IsAutInvariant φ → H.IsAutCentralized φ) :
    IsSpecialPGroup q Q ∧
      frattini Q = commutator Q ∧
      (frattini Q).IsAutCentralized φ ∧
      (commutator Q).IsAutCentralized φ ∧
      (MulAut.mapQuotient (frattini Q)).comp φ ≠ 1 ∧
      Subgroup.IsIrreducibleAutAction ((MulAut.mapQuotient (frattini Q)).comp φ) ∧
      Subgroup.IsIrreducibleAutAction ((MulAut.mapQuotient (commutator Q)).comp φ) :=
  ⟨hQ.isSpecialPGroup_of_coprime_aut_centralizes_proper hq hcop hnt hproper,
    hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper hq hcop hnt hproper,
    Subgroup.isAutCentralized_frattini_of_aut_centralizes_proper hnt hproper,
    hQ.isAutCentralized_commutator_of_aut_centralizes_proper hq hnt hproper,
    hQ.mapQuotient_frattini_comp_ne_one_of_coprime hq hcop hnt,
    hQ.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper hq hcop hnt
      hproper,
    hQ.isIrreducibleAutAction_mapQuotient_commutator_of_coprime_aut_centralizes_proper hq hcop hnt
      hproper⟩

end HallCoprimeCritical

end IsPGroup

/-! ### 4. Internal conjugation action on normal $p$-subgroups -/

namespace Subgroup

section ConjNormalHom

variable {G : Type*} [Group G]

/-- The conjugation action `PaperLib.Subgroup.conjNormalHom Q P` is trivial if and only if $P$
centralizes $Q$ in $G$. -/
@[simp, grind =]
theorem conjNormalHom_eq_one_iff {Q P : Subgroup G} [Q.Normal] :
    PaperLib.Subgroup.conjNormalHom Q P = 1 ↔ P ≤ Subgroup.centralizer (Q : Set G) := by
  refine ⟨fun h p hp ↦ Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_,
    fun h ↦ MonoidHom.ext fun p ↦ MulEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · have hfix := congrArg Subtype.val
      (DFunLike.congr_fun (DFunLike.congr_fun h ⟨p, hp⟩) ⟨x, hx⟩)
    simp only [PaperLib.Subgroup.coe_conjNormalHom_apply, MonoidHom.one_apply,
      MulAut.one_apply] at hfix
    exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
  · simp only [PaperLib.Subgroup.coe_conjNormalHom_apply, MonoidHom.one_apply, MulAut.one_apply]
    exact mul_inv_eq_iff_eq_mul.mpr ((Subgroup.mem_centralizer_iff.mp
        (h p.property) x.val x.property).symm)

end ConjNormalHom

end Subgroup

namespace IsPGroup

section InternalConjugation

variable {G : Type*} [Group G] {Q P : Subgroup G} [Q.Normal] [Finite Q] [Finite P]

/-- **Hall's theorem for internal conjugation on a normal $q$-subgroup (intrinsic form)**: if
$Q \trianglelefteq G$ is a finite $q$-group ($q$ prime) and $P \le G$ is a finite subgroup with
$\gcd(|P|, q) = 1$ not centralizing $Q$, such that $P$ centralizes every proper
`PaperLib.Subgroup.conjNormalHom Q P`-invariant subgroup of $Q$, then $Q$ is special with
$[Q, Q] = \Phi(Q)$, $P$ centralizes $[Q, Q]$, and $P$ acts irreducibly on $Q / [Q, Q]$. -/
theorem isSpecialPGroup_and_irreducible_of_coprime_conjNormalHom_centralizes_proper
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) (hcop : Nat.Coprime (Nat.card P) q)
    (hncent : ¬ P ≤ Subgroup.centralizer (Q : Set G))
    (hproper : ∀ H : Subgroup Q, H < ⊤ →
      H.IsAutInvariant (PaperLib.Subgroup.conjNormalHom Q P) →
      H.IsAutCentralized (PaperLib.Subgroup.conjNormalHom Q P)) :
    IsSpecialPGroup q Q ∧
      commutator Q = frattini Q ∧
      (commutator Q).IsAutCentralized (PaperLib.Subgroup.conjNormalHom Q P) ∧
      Subgroup.IsIrreducibleAutAction
        ((MulAut.mapQuotient (commutator Q)).comp (PaperLib.Subgroup.conjNormalHom Q P)) := by
  have hnt : PaperLib.Subgroup.conjNormalHom Q P ≠ 1 :=
    mt Subgroup.conjNormalHom_eq_one_iff.mp hncent
  obtain ⟨hspec, hfrat_comm, -, hcomm_cent, -, -, hirr_comm⟩ :=
    hQ.special_and_irreducible_of_coprime_aut_centralizes_proper hq hcop hnt hproper
  exact ⟨hspec, hfrat_comm.symm, hcomm_cent, hirr_comm⟩

/-- **Hall's theorem for internal conjugation on a normal $q$-subgroup (ambient subgroup form)**:
if $Q \trianglelefteq G$ is a finite $q$-group ($q$ prime), $P \le G$ is a finite subgroup with
$\gcd(|P|, q) = 1$ not centralizing $Q$, and every proper subgroup $H < Q$ normalized by $P$ is
centralized by $P$, then $Q$ is special with $[Q, Q] = \Phi(Q)$, $P \le C_G([Q, Q])$, and $P$ acts
irreducibly on $Q / [Q, Q]$. -/
theorem isSpecialPGroup_and_irreducible_of_coprime_normalizer_le_centralizer
    {q : ℕ} (hq : q.Prime) (hQ : IsPGroup q Q) (hcop : Nat.Coprime (Nat.card P) q)
    (hncent : ¬ P ≤ Subgroup.centralizer (Q : Set G))
    (hproper : ∀ H : Subgroup G, H < Q →
      P ≤ Subgroup.normalizer (H : Set G) → P ≤ Subgroup.centralizer (H : Set G)) :
    IsSpecialPGroup q Q ∧
      commutator Q = frattini Q ∧
      P ≤ Subgroup.centralizer ((⁅Q, Q⁆ : Subgroup G) : Set G) ∧
      Subgroup.IsIrreducibleAutAction
        ((MulAut.mapQuotient (commutator Q)).comp (PaperLib.Subgroup.conjNormalHom Q P)) := by
  have hproper' : ∀ K : Subgroup Q, K < ⊤ →
      K.IsAutInvariant (PaperLib.Subgroup.conjNormalHom Q P) →
      K.IsAutCentralized (PaperLib.Subgroup.conjNormalHom Q P) := by
    intro K hK_lt hK_inv
    let H : Subgroup G := K.map Q.subtype
    have hH_le : H ≤ Q := by rintro _ ⟨x, -, rfl⟩; exact x.property
    have hH_lt : H < Q := lt_of_le_of_ne hH_le fun heq ↦ hK_lt.ne <| by
      rw [← Subgroup.comap_map_eq_self_of_injective Q.subtype_injective K,
        show K.map Q.subtype = Q from heq]
      exact (Subgroup.eq_top_iff' _).mpr fun x ↦ x.property
    have hP_norm : P ≤ Subgroup.normalizer (H : Set G) := fun p hp ↦
      Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun hg ↦ by
        rcases hg with ⟨x, hx, rfl⟩
        exact ⟨PaperLib.Subgroup.conjNormalHom Q P ⟨p, hp⟩ x,
          hK_inv.apply_mem ⟨p, hp⟩ hx, rfl⟩, fun hconj ↦ by
        rcases hconj with ⟨y, hy, hy_eq⟩
        refine ⟨PaperLib.Subgroup.conjNormalHom Q P ⟨p⁻¹, P.inv_mem hp⟩ y,
          hK_inv.apply_mem ⟨p⁻¹, P.inv_mem hp⟩ hy, ?_⟩
        have hy_val : (y : G) = p * g * p⁻¹ := hy_eq
        change p⁻¹ * (y : G) * (p⁻¹)⁻¹ = g
        rw [hy_val]; group⟩
    have hP_cent := hproper H hH_lt hP_norm
    exact fun p x hx ↦ Subtype.ext <| mul_inv_eq_iff_eq_mul.mpr
      ((Subgroup.mem_centralizer_iff.mp (hP_cent p.property) x.val ⟨x, hx, rfl⟩).symm)
  obtain ⟨hspec, hcomm_frat, hcomm_cent, hirr⟩ :=
    hQ.isSpecialPGroup_and_irreducible_of_coprime_conjNormalHom_centralizes_proper hq hcop hncent
      hproper'
  have hmap_comm : (commutator Q).map Q.subtype = ⁅Q, Q⁆ := by
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, Q.range_subtype]
  have hP_cent_comm : P ≤ Subgroup.centralizer ((⁅Q, Q⁆ : Subgroup G) : Set G) := by
    rw [← hmap_comm]
    intro p hp
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hfix := congrArg Subtype.val (hcomm_cent ⟨p, hp⟩ x hx)
    exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
  exact ⟨hspec, hcomm_frat, hP_cent_comm, hirr⟩

end InternalConjugation

end IsPGroup

/-! ### 5. Concrete abelian, non-abelian, and coprimality-sharpness witnesses -/

namespace Group

section Witnesses

private def zmodPowAction {n : ℕ} [NeZero n] {G : Type*} [Group G] (α : MulAut G)
    (hα : α ^ n = 1) : Multiplicative (ZMod n) →* MulAut G where
  toFun c := α ^ (Multiplicative.toAdd c).val
  map_one' := by change α ^ (0 : ZMod n).val = 1; rw [ZMod.val_zero, pow_zero]
  map_mul' c₁ c₂ := by
    let u := Multiplicative.toAdd c₁
    let v := Multiplicative.toAdd c₂
    change α ^ (u + v).val = α ^ u.val * α ^ v.val
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (u.val + v.val) n]
    rw [pow_add, pow_mul, hα, one_pow, one_mul]

/-- Order-$3$ automorphism of the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` given
additively by $(x, y) \mapsto (y, x + y)$. -/
def kleinFourOrderThreeAut : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2)
  invFun y := Multiplicative.ofAdd (y.toAdd.1 + y.toAdd.2, y.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Underlying function formula for `kleinFourOrderThreeAut`. -/
theorem kleinFourOrderThreeAut_def :
    (kleinFourOrderThreeAut :
        Multiplicative (ZMod 2 × ZMod 2) → Multiplicative (ZMod 2 × ZMod 2)) =
      fun x ↦ Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2) := (rfl)

private lemma kleinFourOrderThreeAut_pow_three : kleinFourOrderThreeAut ^ 3 = 1 :=
  MulEquiv.ext (by decide)

/-- Coprime action of the cyclic group `Multiplicative (ZMod 3)` of order $3$ on
`Multiplicative (ZMod 2 × ZMod 2)` generated by `kleinFourOrderThreeAut`. -/
def kleinFourOrderThreeAction :
    Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 2 × ZMod 2)) :=
  zmodPowAction kleinFourOrderThreeAut kleinFourOrderThreeAut_pow_three

/-- Unfolding formula for `kleinFourOrderThreeAction`. -/
theorem kleinFourOrderThreeAction_def (c : Multiplicative (ZMod 3)) :
    kleinFourOrderThreeAction c = kleinFourOrderThreeAut ^ (Multiplicative.toAdd c).val := (rfl)

/-- Pointwise evaluation of `kleinFourOrderThreeAction`. -/
@[simp, grind =]
theorem kleinFourOrderThreeAction_apply (c : Multiplicative (ZMod 3))
    (x : Multiplicative (ZMod 2 × ZMod 2)) :
    kleinFourOrderThreeAction c x =
      (kleinFourOrderThreeAut ^ (Multiplicative.toAdd c).val) x := (rfl)

/-- `kleinFourOrderThreeAction` is a non-identity action. -/
theorem kleinFourOrderThreeAction_ne_one : kleinFourOrderThreeAction ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3)))
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  revert h1; decide

/-- `kleinFourOrderThreeAction` acts irreducibly on `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem isIrreducibleAutAction_kleinFourOrderThreeAction :
    Subgroup.IsIrreducibleAutAction kleinFourOrderThreeAction := by
  refine ⟨Subgroup.nontrivial_of_aut_ne_one kleinFourOrderThreeAction_ne_one, fun H hH ↦ ?_⟩
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxH, hx1⟩ : ∃ x ∈ H, x ≠ 1 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr fun y hy ↦ Subgroup.mem_bot.mpr (hall y hy))
    have horb : ∀ u v : Multiplicative (ZMod 2 × ZMod 2), u ≠ 1 →
        v = 1 ∨ ∃ c : Multiplicative (ZMod 3),
          (kleinFourOrderThreeAut ^ (Multiplicative.toAdd c).val) u = v := by decide
    refine (Subgroup.eq_top_iff' H).mpr fun y ↦ ?_
    rcases horb x y hx1 with rfl | ⟨c, rfl⟩
    · exact H.one_mem
    · exact hH.apply_mem c hxH

/-- Every proper `kleinFourOrderThreeAction`-invariant subgroup of
`Multiplicative (ZMod 2 × ZMod 2)` is centralized by `kleinFourOrderThreeAction`. -/
theorem isAutCentralized_of_lt_top_kleinFourOrderThreeAction
    {H : Subgroup (Multiplicative (ZMod 2 × ZMod 2))} (hH_lt : H < ⊤)
    (hH_inv : H.IsAutInvariant kleinFourOrderThreeAction) :
    H.IsAutCentralized kleinFourOrderThreeAction := by
  have hbot :=
    (isIrreducibleAutAction_kleinFourOrderThreeAction.eq_bot_or_eq_top hH_inv).resolve_right
      hH_lt.ne
  exact hbot ▸ Subgroup.isAutCentralized_bot kleinFourOrderThreeAction

/-- Abelian `[Nontrivial]` witness for Hall's theorem: `kleinFourOrderThreeAction` satisfies all
hypotheses of `IsPGroup.isSpecialPGroup_of_coprime_aut_centralizes_proper` on the commutative
$2$-group `Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem isSpecialPGroup_two_of_kleinFourOrderThreeAction :
    IsSpecialPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) ∧
      frattini (Multiplicative (ZMod 2 × ZMod 2)) =
        commutator (Multiplicative (ZMod 2 × ZMod 2)) := by
  have hQ : IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) :=
    IsPGroup.of_card (n := 2)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; rfl)
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 3))) 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  exact ⟨hQ.isSpecialPGroup_of_coprime_aut_centralizes_proper Nat.prime_two hcop
      kleinFourOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_kleinFourOrderThreeAction,
    hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper Nat.prime_two hcop
      kleinFourOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_kleinFourOrderThreeAction⟩

/-- Order-$3$ automorphism of `QuaternionGroup 2` ($Q_8$) fixing `{a 0, a 2}` and cycling the
three imaginary quaternion generators `a 1 ↦ xa 0 ↦ xa 1 ↦ a 1`. -/
def quaternionImaginaryCycleAut : MulAut (QuaternionGroup 2) where
  toFun
    | .a 0 => .a 0 | .a 1 => .xa 0 | .a 2 => .a 2 | .a 3 => .xa 2
    | .xa 0 => .xa 1 | .xa 1 => .a 1 | .xa 2 => .xa 3 | .xa 3 => .a 3
  invFun
    | .a 0 => .a 0 | .a 1 => .xa 1 | .a 2 => .a 2 | .a 3 => .xa 3
    | .xa 0 => .a 1 | .xa 1 => .xa 0 | .xa 2 => .a 3 | .xa 3 => .xa 2
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Underlying function formula for `quaternionImaginaryCycleAut`. -/
theorem quaternionImaginaryCycleAut_def :
    (quaternionImaginaryCycleAut : QuaternionGroup 2 → QuaternionGroup 2) = fun
      | .a 0 => .a 0 | .a 1 => .xa 0 | .a 2 => .a 2 | .a 3 => .xa 2
      | .xa 0 => .xa 1 | .xa 1 => .a 1 | .xa 2 => .xa 3 | .xa 3 => .a 3 := (rfl)

private lemma quaternionImaginaryCycleAut_pow_three : quaternionImaginaryCycleAut ^ 3 = 1 :=
  MulEquiv.ext (by decide)

/-- Coprime action of `Multiplicative (ZMod 3)` on `QuaternionGroup 2` ($Q_8$) generated by
`quaternionImaginaryCycleAut`. -/
def quaternionOrderThreeAction :
    Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) :=
  zmodPowAction quaternionImaginaryCycleAut quaternionImaginaryCycleAut_pow_three

/-- Unfolding formula for `quaternionOrderThreeAction`. -/
theorem quaternionOrderThreeAction_def (c : Multiplicative (ZMod 3)) :
    quaternionOrderThreeAction c =
      quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val := (rfl)

/-- Pointwise evaluation of `quaternionOrderThreeAction`. -/
@[simp, grind =]
theorem quaternionOrderThreeAction_apply (c : Multiplicative (ZMod 3)) (x : QuaternionGroup 2) :
    quaternionOrderThreeAction c x =
      (quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val) x := (rfl)

/-- `quaternionOrderThreeAction` is a non-identity action on `QuaternionGroup 2`. -/
theorem quaternionOrderThreeAction_ne_one : quaternionOrderThreeAction ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 3)))
    (QuaternionGroup.a 1)
  revert h1; decide

private lemma eq_top_of_a_one_mem_quaternionOrderThreeAction
    {H : Subgroup (QuaternionGroup 2)} (hH_inv : H.IsAutInvariant quaternionOrderThreeAction)
    (ha1 : (QuaternionGroup.a 1 : QuaternionGroup 2) ∈ H) : H = ⊤ := by
  have hxa0 : (QuaternionGroup.xa 0 : QuaternionGroup 2) ∈ H :=
    hH_inv.apply_mem (Multiplicative.ofAdd 1) ha1
  have hgen : ∀ y : QuaternionGroup 2,
      ∃ j : Fin 4, y = (.a 1) ^ j.val ∨ y = .xa 0 * (.a 1) ^ j.val := by decide
  refine (Subgroup.eq_top_iff' H).mpr fun y ↦ ?_
  rcases hgen y with ⟨j, rfl | rfl⟩
  · exact H.pow_mem ha1 j.val
  · exact H.mul_mem hxa0 (H.pow_mem ha1 j.val)

/-- Every proper `quaternionOrderThreeAction`-invariant subgroup of `QuaternionGroup 2` lies in
`{a 0, a 2}` and is centralized by `quaternionOrderThreeAction`. -/
theorem isAutCentralized_of_lt_top_quaternionOrderThreeAction
    {H : Subgroup (QuaternionGroup 2)} (hH_lt : H < ⊤)
    (hH_inv : H.IsAutInvariant quaternionOrderThreeAction) :
    H.IsAutCentralized quaternionOrderThreeAction := by
  have horb : ∀ x : QuaternionGroup 2, x ≠ .a 0 → x ≠ .a 2 →
      ∃ c : Multiplicative (ZMod 3),
        (quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val) x = .a 1 ∨
          (quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val) x⁻¹ = .a 1 := by decide
  have hfix : ∀ c : Multiplicative (ZMod 3),
      (quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val) (.a 0) = .a 0 ∧
        (quaternionImaginaryCycleAut ^ (Multiplicative.toAdd c).val) (.a 2) = .a 2 := by decide
  intro c x hxH
  by_cases hx0 : x = .a 0
  · rw [hx0]; exact (hfix c).1
  · by_cases hx2 : x = .a 2
    · rw [hx2]; exact (hfix c).2
    · exfalso
      obtain ⟨d, hd | hd⟩ := horb x hx0 hx2
      · exact hH_lt.ne (eq_top_of_a_one_mem_quaternionOrderThreeAction hH_inv
          (hd ▸ hH_inv.apply_mem d hxH))
      · exact hH_lt.ne (eq_top_of_a_one_mem_quaternionOrderThreeAction hH_inv
          (hd ▸ hH_inv.apply_mem d (H.inv_mem hxH)))

/-- Non-abelian `[Nontrivial]` witness for Hall's theorem on `QuaternionGroup 2` ($Q_8$):
`quaternionOrderThreeAction` satisfies all hypotheses of Hall's theorem on a noncommutative
$2$-group, yielding `IsSpecialPGroup 2 (QuaternionGroup 2)`, $\Phi(Q_8) = [Q_8, Q_8] = Z(Q_8)$,
and irreducibility on $Q_8 / \Phi(Q_8)$. -/
theorem isSpecialPGroup_and_irreducible_quaternionOrderThreeAction :
    ¬ IsMulCommutative (QuaternionGroup 2) ∧
      IsSpecialPGroup 2 (QuaternionGroup 2) ∧
      frattini (QuaternionGroup 2) = commutator (QuaternionGroup 2) ∧
      commutator (QuaternionGroup 2) = Subgroup.center (QuaternionGroup 2) ∧
      Subgroup.IsIrreducibleAutAction
        ((MulAut.mapQuotient (frattini (QuaternionGroup 2))).comp quaternionOrderThreeAction) := by
  have hQ : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl)
  have hnc : ¬ IsMulCommutative (QuaternionGroup 2) := fun hcomm ↦ by
    have h1 := hcomm.is_comm.comm (QuaternionGroup.a 1 : QuaternionGroup 2) (.xa 0)
    revert h1; decide
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 3))) 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide
  exact ⟨hnc,
    hQ.isSpecialPGroup_of_coprime_aut_centralizes_proper Nat.prime_two hcop
      quaternionOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_quaternionOrderThreeAction,
    hQ.frattini_eq_commutator_of_coprime_aut_centralizes_proper Nat.prime_two hcop
      quaternionOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_quaternionOrderThreeAction,
    hQ.commutator_eq_center_of_not_isMulCommutative_of_coprime_aut_centralizes_proper Nat.prime_two
      hnc hcop quaternionOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_quaternionOrderThreeAction,
    hQ.isIrreducibleAutAction_mapQuotient_frattini_of_coprime_aut_centralizes_proper Nat.prime_two
      hcop quaternionOrderThreeAction_ne_one fun _ ↦
        isAutCentralized_of_lt_top_quaternionOrderThreeAction⟩

/-- Inversion automorphism $x \mapsto x^{-1}$ on `Multiplicative (ZMod 4)`. -/
def zmodFourInvAut : MulAut (Multiplicative (ZMod 4)) where
  toFun x := x⁻¹
  invFun x := x⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := mul_inv x y

/-- Underlying function formula for `zmodFourInvAut`. -/
theorem zmodFourInvAut_def :
    (zmodFourInvAut : Multiplicative (ZMod 4) → Multiplicative (ZMod 4)) = fun x ↦ x⁻¹ := (rfl)

private lemma zmodFourInvAut_pow_two : zmodFourInvAut ^ 2 = 1 :=
  MulEquiv.ext (by decide)

/-- Non-coprime action of `Multiplicative (ZMod 2)` on `Multiplicative (ZMod 4)` by inversion,
demonstrating the sharpness of $\gcd(|A|, q) = 1$ in Hall's theorem. -/
def zmodFourInvAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 4)) :=
  zmodPowAction zmodFourInvAut zmodFourInvAut_pow_two

/-- Unfolding formula for `zmodFourInvAction`. -/
theorem zmodFourInvAction_def (c : Multiplicative (ZMod 2)) :
    zmodFourInvAction c = zmodFourInvAut ^ (Multiplicative.toAdd c).val := (rfl)

/-- Pointwise evaluation of `zmodFourInvAction`. -/
@[simp, grind =]
theorem zmodFourInvAction_apply (c : Multiplicative (ZMod 2)) (x : Multiplicative (ZMod 4)) :
    zmodFourInvAction c x = (zmodFourInvAut ^ (Multiplicative.toAdd c).val) x := (rfl)

/-- `zmodFourInvAction` is nontrivial (`1 ↦ -1 = 3` in `ZMod 4`). -/
theorem zmodFourInvAction_ne_one : zmodFourInvAction ≠ 1 := fun h ↦ by
  have h1 := DFunLike.congr_fun
    (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2)))
    (Multiplicative.ofAdd (1 : ZMod 4))
  revert h1; decide

/-- Every proper subgroup of `Multiplicative (ZMod 4)` is centralized by `zmodFourInvAction`. -/
theorem isAutCentralized_of_lt_top_zmodFourInvAction
    {H : Subgroup (Multiplicative (ZMod 4))} (hH_lt : H < ⊤) :
    H.IsAutCentralized zmodFourInvAction := by
  have hgen : ∀ x : Multiplicative (ZMod 4), x ≠ .ofAdd 0 → x ≠ .ofAdd 2 →
      ∀ y : Multiplicative (ZMod 4), ∃ k : Fin 4, x ^ k.val = y := by decide
  have hfix : ∀ c : Multiplicative (ZMod 2),
      (zmodFourInvAut ^ (Multiplicative.toAdd c).val) (.ofAdd 0) = .ofAdd 0 ∧
        (zmodFourInvAut ^ (Multiplicative.toAdd c).val) (.ofAdd 2) = .ofAdd 2 := by decide
  intro c x hxH
  by_cases hx0 : x = .ofAdd 0
  · rw [hx0]; exact (hfix c).1
  · by_cases hx2 : x = .ofAdd 2
    · rw [hx2]; exact (hfix c).2
    · exfalso; refine hH_lt.ne ((Subgroup.eq_top_iff' H).mpr fun y ↦ ?_)
      obtain ⟨k, rfl⟩ := hgen x hx0 hx2 y
      exact H.pow_mem hxH k.val

/-- Without coprimality, `zmodFourInvAction` acts trivially on the Frattini quotient of
`Multiplicative (ZMod 4)` despite `zmodFourInvAction ≠ 1`. -/
theorem mapQuotient_frattini_comp_zmodFourInvAction_eq_one :
    (MulAut.mapQuotient (frattini (Multiplicative (ZMod 4)))).comp zmodFourInvAction = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : IsPGroup 2 (Multiplicative (ZMod 4)) := isPGroup_two_multiplicative_zmod_four
  refine MonoidHom.ext fun c ↦ MonoidHom.mem_ker.mp <|
    (MulAut.mem_ker_mapQuotient_iff _).mpr fun x ↦ ?_
  have hsq : ∃ y : Multiplicative (ZMod 4),
      y ^ (2 ^ 1) = x⁻¹ * zmodFourInvAction c x := by revert c x; decide
  obtain ⟨y, hy⟩ := hsq
  exact (QuotientGroup.eq.mpr (hQ.top_agemo_one_le_frattini
    (hy ▸ Subgroup.pow_mem_agemo (Subgroup.mem_top y)))).symm

/-- `Multiplicative (ZMod 4)` is not a special $2$-group, showing that coprimality cannot be
dropped in `IsPGroup.isSpecialPGroup_of_coprime_aut_centralizes_proper`. -/
theorem not_isSpecialPGroup_two_multiplicative_zmod_four :
    ¬ IsSpecialPGroup 2 (Multiplicative (ZMod 4)) := by
  rw [isSpecialPGroup_iff]
  rintro ⟨-, ⟨-, hpow⟩ | ⟨hfrat_comm, -⟩⟩
  · have h1 := hpow (Multiplicative.ofAdd (1 : ZMod 4))
    revert h1; decide
  · have hcomm : commutator (Multiplicative (ZMod 4)) = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id _))
    have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ frattini (Multiplicative (ZMod 4)) := by
      rw [frattini_multiplicative_zmod_four]
      exact Subgroup.mem_zpowers _
    rw [hfrat_comm, hcomm, Subgroup.mem_bot] at hmem
    revert hmem; decide

end Witnesses

end Group

end
