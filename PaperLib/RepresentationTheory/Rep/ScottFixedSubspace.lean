module

public import PaperLib.GroupTheory.Presentation.FuchsianGroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible

import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Dual

/-!
# Scott's Fixed-Point Codimension Theorem and Character Obstructions

For a commutative ring or field $K$, a group $G$, and a $K$-linear representation $(\rho, V)$,
this module develops fixed-point codimension theory and Scott's fixed-point codimension theorem
(Scott 1977) over arbitrary fields (characteristic-free) and arbitrary groups:

1. **Displacement operator, fixed subspaces, and duality (`Representation.dispMap`,
   `Representation.fixedSubspace`)**: $\delta_\rho(g) = \rho(g) - \mathrm{id}_V$, $V^g =
   \ker(\delta_\rho(g))$, conjugation equivariance $V^g \simeq_R V^{h g h^{-1}}$,
   $V^G = \bigcap_{g \in G} V^g$, and coinvariant-kernel duality $\mathrm{Ann}(K(V)) = (V^*)^G$.
2. **Fixed-point codimension (`Representation.fixedCodim`, `Representation.groupFixedCodim`,
   `Representation.dualGroupFixedCodim`)**: for finite-dimensional representations over a field $K$,
   $\mathrm{codim}_K(V^g) = \dim_K \mathrm{im}(\delta_\rho(g))$, conjugation invariance, and
   $\mathrm{codim}_K((V^*)^G) = \dim_K K(V)$.
3. **Scott's theorem (`Representation.scott_fixedCodim_sum_ge`,
   `Representation.scott_fixedCodim_sum_ge_restrict`)**: for any tuple $t_0, \dots, t_{s-1}$ in $G$
   with $\prod_j t_j = 1$ and $H = \langle t_0, \dots, t_{s-1} \rangle$,
   $\mathrm{codim}_K(V^H) + \mathrm{codim}_K((V^*)^H) \le \sum_j \mathrm{codim}_K(V^{t_j})$,
   proved via prefix-product telescoping on $V \to \prod_j \mathrm{im}(\delta_\rho(t_j)) \to V$,
   together with the nontrivial irreducible specialization
   `Representation.scott_fixedCodim_sum_ge_two_mul_finrank`
   ($2 \dim_K V \le \sum_j \mathrm{codim}_K(V^{t_j})$).
4. **Fuchsian specializations and obstructions**: general-genus $g_0 \ge 0$ Fuchsian generating
   vector inequality and genus-zero character/conjugacy-class non-generation obstructions.
5. **Sharpness and modular characteristic-$2$ witnesses**: concrete $2$-dimensional standard
   representation `Representation.permFinThreeStdRep` of $\mathrm{Perm}(\mathrm{Fin}\,3)$ on the
   trace-zero hyperplane of $K^3$ over $\mathbb{Q}$ and $\mathbb{F}_2$ (where
   $\lvert S_3 \rvert = 6 = 0$), exhibiting exact equality $4 = 1 + 1 + 2$, a product-$1$
   non-generating triple ($2 < 4$), $3$-transposition impossibility ($3 < 4$), and sharpness
   counterexamples showing both nontriviality and irreducibility are necessary for the
   $2 \dim_K V$ lower bound.

## Main declarations

* `Representation.dispMap`, `Representation.fixedSubspace`,
  `Representation.invariants_eq_iInf_fixedSubspace`, `Representation.fixedSubspaceConjEquiv`,
  `Representation.dualAnnihilator_coinvariantsKer_eq_invariants_dual`.
* `Representation.fixedCodim`, `Representation.fixedCodim_eq_finrank_range_dispMap`,
  `Representation.finrank_fixedSubspace_eq_of_isConj`, `Representation.fixedCodim_eq_of_isConj`,
  `Representation.groupFixedCodim`, `Representation.dualGroupFixedCodim`,
  `Representation.dualGroupFixedCodim_eq_finrank_coinvariantsKer`.
* `Representation.scottPrefixProd`, `Representation.closure_range_conj_scottPrefixProd_eq`,
  `Representation.scottDiagMap`, `Representation.scottSumMap`,
  `Representation.ker_scottDiagMap_eq_invariants`,
  `Representation.range_scottSumMap_comp_subtype_eq_coinvariantsKer`,
  `Representation.scott_fixedCodim_sum_ge_restrict`, `Representation.scott_fixedCodim_sum_ge`,
  `Representation.invariants_eq_bot_of_isIrreducible_of_nontrivial`,
  `Representation.dual_invariants_eq_bot_of_isIrreducible_of_nontrivial`,
  `Representation.groupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial`,
  `Representation.dualGroupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial`,
  `Representation.scott_fixedCodim_sum_ge_two_mul_finrank`.
* `Representation.scott_fixedCodim_sum_ge_of_longProd`,
  `Representation.scott_fixedCodim_sum_ge_of_fuchsianVector`,
  `Representation.not_generatesGroup_of_scott_lt`,
  `Representation.not_exists_isGeneratingVector_of_scott_lt`,
  `Representation.not_exists_isConj_of_scott_lt`.
* `Representation.permFinThreeRep`, `Representation.permFinThreeTraceZero`,
  `Representation.permFinThreeStdRep`, `Representation.permFinThreeSharpGen`,
  `Representation.permFinThreeNonGen`,
  `Representation.scott_fixedCodim_permFinThreeStdRep_eq`,
  `Representation.not_generatesGroup_permFinThreeNonGen`,
  `Representation.not_exists_permFinThree_isConj_triple_transposition`,
  `Representation.scott_fixedCodim_permFinThreeStdRep_zmodTwo_eq`,
  `Representation.scott_two_mul_finrank_counterexample_trivial`,
  `Representation.scott_two_mul_finrank_counterexample_reducible`.
-/

@[expose] public section

namespace Representation

/-! ### Displacement maps, fixed-point subspaces, conjugation, and duality -/

section DisplacementAndFixed

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The displacement linear endomorphism $\delta_\rho(g) := \rho(g) - \mathrm{id}_V$. -/
def dispMap (ρ : Representation R G V) (g : G) : V →ₗ[R] V := ρ g - LinearMap.id

/-- Definitional expansion of `Representation.dispMap`. -/
theorem dispMap_def (ρ : Representation R G V) (g : G) : ρ.dispMap g = ρ g - LinearMap.id := rfl

@[simp, grind =] theorem dispMap_apply (ρ : Representation R G V) (g : G) (v : V) :
    ρ.dispMap g v = ρ g v - v := rfl

@[simp] theorem dispMap_one (ρ : Representation R G V) : ρ.dispMap 1 = 0 := by ext v; simp

/-- The fixed-point subspace $V^g := \ker(\rho(g) - \mathrm{id}_V)$ of $g \in G$. -/
def fixedSubspace (ρ : Representation R G V) (g : G) : Submodule R V := LinearMap.ker (ρ.dispMap g)

/-- Definitional expansion of `Representation.fixedSubspace`. -/
theorem fixedSubspace_def (ρ : Representation R G V) (g : G) :
    ρ.fixedSubspace g = LinearMap.ker (ρ.dispMap g) := rfl

@[simp, grind =] theorem mem_fixedSubspace_iff (ρ : Representation R G V) (g : G) (v : V) :
    v ∈ ρ.fixedSubspace g ↔ ρ g v = v := by
  rw [fixedSubspace_def, LinearMap.mem_ker, dispMap_apply, sub_eq_zero]

@[simp] theorem fixedSubspace_one (ρ : Representation R G V) : ρ.fixedSubspace 1 = ⊤ := by
  ext v; simp

end DisplacementAndFixed

section GroupFixedAndDuality

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [Module R V]

/-- Conjugation equivariance: $\delta_\rho(h g h^{-1}) = \rho(h) \circ \delta_\rho(g) \circ
\rho(h)^{-1}$. -/
theorem dispMap_conj (ρ : Representation R G V) (h g : G) :
    ρ.dispMap (h * g * h⁻¹) = ρ h ∘ₗ ρ.dispMap g ∘ₗ ρ h⁻¹ := by
  ext v; simp only [dispMap_apply, LinearMap.comp_apply, map_sub, map_mul, mul_apply_eq_comp,
    self_inv_apply]

@[simp] theorem fixedSubspace_inv (ρ : Representation R G V) (g : G) :
    ρ.fixedSubspace g⁻¹ = ρ.fixedSubspace g := by
  ext v; simp only [mem_fixedSubspace_iff]; exact ρ.inv_apply_eq_iff.trans eq_comm

/-- Conjugation by $h \in G$ induces an $R$-linear isomorphism
$\rho(h) : V^g \xrightarrow{\sim} V^{h g h^{-1}}$. -/
def fixedSubspaceConjEquiv (ρ : Representation R G V) (g h : G) :
    ρ.fixedSubspace g ≃ₗ[R] ρ.fixedSubspace (h * g * h⁻¹) where
  toFun x := ⟨ρ h x.val, by
    have hx : ρ g x.val = x.val := (mem_fixedSubspace_iff ρ g x.val).mp x.property
    rw [mem_fixedSubspace_iff, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
      inv_self_apply, hx]⟩
  invFun y := ⟨ρ h⁻¹ y.val, by
    have hy : ρ (h * g * h⁻¹) y.val = y.val := (mem_fixedSubspace_iff ρ _ y.val).mp y.property
    rw [mem_fixedSubspace_iff]
    calc ρ g (ρ h⁻¹ y.val) = ρ h⁻¹ (ρ h (ρ g (ρ h⁻¹ y.val))) := (ρ.inv_self_apply h _).symm
      _ = ρ h⁻¹ (ρ (h * g * h⁻¹) y.val) := by simp [map_mul, mul_apply_eq_comp]
      _ = ρ h⁻¹ y.val := by rw [hy]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (ρ.inv_self_apply h x.val)
  right_inv y := Subtype.ext (ρ.self_inv_apply h y.val)

@[simp, grind =] theorem coe_fixedSubspaceConjEquiv_apply (ρ : Representation R G V) (g h : G)
    (x : ρ.fixedSubspace g) : (ρ.fixedSubspaceConjEquiv g h x : V) = ρ h x := rfl

@[simp, grind =] theorem coe_fixedSubspaceConjEquiv_symm_apply (ρ : Representation R G V)
    (g h : G) (y : ρ.fixedSubspace (h * g * h⁻¹)) :
    ((ρ.fixedSubspaceConjEquiv g h).symm y : V) = ρ h⁻¹ y := rfl

end GroupFixedAndDuality

section CommRingInvariants

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- Ambient group invariants as an intersection: $V^G = \bigcap_{g \in G} V^g$. -/
theorem invariants_eq_iInf_fixedSubspace (ρ : Representation R G V) :
    ρ.invariants = ⨅ g : G, ρ.fixedSubspace g := by ext v; simp [mem_invariants]

/-- The dual annihilator of `Coinvariants.ker ρ` equals `ρ.dual.invariants`. -/
theorem dualAnnihilator_coinvariantsKer_eq_invariants_dual (ρ : Representation R G V) :
    (Coinvariants.ker ρ).dualAnnihilator = ρ.dual.invariants := by
  ext ψ
  rw [Submodule.mem_dualAnnihilator, TauCeti.Representation.mem_invariants_dual_iff]
  refine ⟨fun h g u ↦ ?_, fun h v hv ↦ ?_⟩
  · have hmem := h (ρ g u - u) (Coinvariants.sub_mem_ker g u)
    rwa [map_sub, sub_eq_zero] at hmem
  · let q : Coinvariants ρ →ₗ[R] R := Coinvariants.lift ρ ψ fun g ↦ LinearMap.ext fun u ↦ h g u
    simpa [q] using congrArg q ((Coinvariants.mk_eq_zero ρ).mpr hv)

end CommRingInvariants

/-! ### Fixed-point codimensions and duality rank formula -/

section CodimAPI

variable {K G V : Type*} [Field K] [AddCommGroup V] [Module K V]

section MonoidCodim

variable [Monoid G]

/-- Fixed-point codimension $\mathrm{codim}_K(V^g) := \dim_K V - \dim_K V^g$ of a $K$-linear
representation element $g \in G$. -/
noncomputable def fixedCodim (ρ : Representation K G V) (g : G) : ℕ :=
  Module.finrank K V - Module.finrank K (ρ.fixedSubspace g)

/-- Definitional expansion of `Representation.fixedCodim`. -/
theorem fixedCodim_def (ρ : Representation K G V) (g : G) :
    ρ.fixedCodim g = Module.finrank K V - Module.finrank K (ρ.fixedSubspace g) := rfl

@[simp] theorem fixedCodim_one (ρ : Representation K G V) : ρ.fixedCodim 1 = 0 := by
  rw [fixedCodim_def, fixedSubspace_one, finrank_top, Nat.sub_self]

/-- The fixed-point codimension is bounded above by $\dim_K V$. -/
theorem fixedCodim_le_finrank (ρ : Representation K G V) (g : G) :
    ρ.fixedCodim g ≤ Module.finrank K V := Nat.sub_le _ _

/-- Dimension conservation: $\mathrm{codim}_K(V^g) + \dim_K V^g = \dim_K V$. -/
theorem fixedCodim_add_finrank_fixedSubspace [Module.Finite K V] (ρ : Representation K G V)
    (g : G) : ρ.fixedCodim g + Module.finrank K (ρ.fixedSubspace g) = Module.finrank K V :=
  Nat.sub_add_cancel (Submodule.finrank_le _)

/-- Rank-nullity identity: $\mathrm{codim}_K(V^g) = \dim_K \mathrm{im}(\rho(g) - \mathrm{id}_V)$. -/
theorem fixedCodim_eq_finrank_range_dispMap [Module.Finite K V] (ρ : Representation K G V)
    (g : G) : ρ.fixedCodim g = Module.finrank K (LinearMap.range (ρ.dispMap g)) := by
  have h1 := ρ.fixedCodim_add_finrank_fixedSubspace g
  have h2 := (ρ.dispMap g).finrank_range_add_finrank_ker
  rw [← fixedSubspace_def] at h2; omega

end MonoidCodim

section GroupCodim

variable [Group G]

@[simp] theorem fixedCodim_inv (ρ : Representation K G V) (g : G) :
    ρ.fixedCodim g⁻¹ = ρ.fixedCodim g := by rw [fixedCodim_def, fixedCodim_def, fixedSubspace_inv]

/-- Conjugate group elements have fixed-point subspaces of equal dimension. -/
theorem finrank_fixedSubspace_eq_of_isConj (ρ : Representation K G V)
    {g₁ g₂ : G} (hconj : IsConj g₁ g₂) :
    Module.finrank K (ρ.fixedSubspace g₁) = Module.finrank K (ρ.fixedSubspace g₂) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp hconj; exact (ρ.fixedSubspaceConjEquiv g₁ c).finrank_eq

/-- Conjugate group elements have equal fixed-point codimension. -/
theorem fixedCodim_eq_of_isConj (ρ : Representation K G V) {g₁ g₂ : G}
    (hconj : IsConj g₁ g₂) : ρ.fixedCodim g₁ = ρ.fixedCodim g₂ := by
  rw [fixedCodim_def, fixedCodim_def, ρ.finrank_fixedSubspace_eq_of_isConj hconj]

/-- Group-invariant codimension $\mathrm{codim}_K(V^G) := \dim_K V - \dim_K V^G$. -/
noncomputable def groupFixedCodim (ρ : Representation K G V) : ℕ :=
  Module.finrank K V - Module.finrank K ρ.invariants

/-- Definitional expansion of `Representation.groupFixedCodim`. -/
theorem groupFixedCodim_def (ρ : Representation K G V) :
    ρ.groupFixedCodim = Module.finrank K V - Module.finrank K ρ.invariants := rfl

/-- Dimension conservation: $\mathrm{codim}_K(V^G) + \dim_K V^G = \dim_K V$. -/
theorem groupFixedCodim_add_finrank_invariants [Module.Finite K V] (ρ : Representation K G V) :
    ρ.groupFixedCodim + Module.finrank K ρ.invariants = Module.finrank K V :=
  Nat.sub_add_cancel (Submodule.finrank_le _)

/-- The group-invariant codimension is bounded above by $\dim_K V$. -/
theorem groupFixedCodim_le_finrank (ρ : Representation K G V) :
    ρ.groupFixedCodim ≤ Module.finrank K V := Nat.sub_le _ _

/-- Dual group-invariant codimension $\mathrm{codim}_K((V^*)^G)$ of the contragredient
representation $\rho^*$. -/
noncomputable def dualGroupFixedCodim (ρ : Representation K G V) : ℕ :=
  groupFixedCodim ρ.dual

/-- Definitional expansion of `Representation.dualGroupFixedCodim`. -/
theorem dualGroupFixedCodim_def (ρ : Representation K G V) :
    ρ.dualGroupFixedCodim = groupFixedCodim ρ.dual := rfl

/-- Duality formula: $\mathrm{codim}_K((V^*)^G) = \dim_K K(V)$. -/
theorem dualGroupFixedCodim_eq_finrank_coinvariantsKer [Module.Finite K V]
    (ρ : Representation K G V) : ρ.dualGroupFixedCodim = Module.finrank K (Coinvariants.ker ρ) := by
  rw [dualGroupFixedCodim_def, groupFixedCodim_def, Subspace.dual_finrank_eq,
    ← dualAnnihilator_coinvariantsKer_eq_invariants_dual]
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (Coinvariants.ker ρ)
  omega

/-- Restricting along a surjective group homomorphism preserves `groupFixedCodim`. -/
theorem groupFixedCodim_comp_of_surjective {H : Type*} [Group H]
    (ρ : Representation K G V) (f : H →* G) (hf : Function.Surjective f) :
    groupFixedCodim (ρ.comp f) = ρ.groupFixedCodim := by
  rw [groupFixedCodim_def, groupFixedCodim_def, invariants_comp_of_surjective ρ f hf]

/-- Restricting along a surjective group homomorphism preserves `dualGroupFixedCodim`. -/
theorem dualGroupFixedCodim_comp_of_surjective {H : Type*} [Group H]
    (ρ : Representation K G V) (f : H →* G) (hf : Function.Surjective f) :
    dualGroupFixedCodim (ρ.comp f) = ρ.dualGroupFixedCodim := by
  rw [dualGroupFixedCodim_def, dualGroupFixedCodim_def, dual_comp,
    groupFixedCodim_comp_of_surjective ρ.dual f hf]

end GroupCodim

end CodimAPI

/-! ### Prefix products, telescoping closures, and Scott's theorem -/

section PrefixProducts

variable {G : Type*}

/-- Prefix product $p_j = t_0 t_1 \cdots t_{j-1}$ of a finite tuple $t : \mathrm{Fin}\,s \to G$. -/
def scottPrefixProd [Monoid G] {s : ℕ} (t : Fin s → G) (j : Fin s) : G :=
  ((List.ofFn t).take j).prod

@[simp] theorem scottPrefixProd_zero [Monoid G] {s : ℕ} [NeZero s] (t : Fin s → G) :
    scottPrefixProd t 0 = 1 := by simp [scottPrefixProd]

/-- Right multiplication by $t_j$ advances the prefix product: $p_j t_j = \prod_{k \le j} t_k$. -/
theorem scottPrefixProd_mul_eq [Monoid G] {s : ℕ} (t : Fin s → G) (j : Fin s) :
    scottPrefixProd t j * t j = ((List.ofFn t).take (j.val + 1)).prod := by
  have hj : j.val < (List.ofFn t).length := by simp
  rw [scottPrefixProd, (List.take_concat_get' (List.ofFn t) j.val hj).symm, List.prod_append,
    List.prod_singleton, List.getElem_ofFn]

/-- When $\prod_{j=0}^{s-1} t_j = 1$, cyclic prefix products satisfy $p_j t_j = p_{j+1}$. -/
theorem scottPrefixProd_mul_eq_add_one [Monoid G] {s : ℕ} [NeZero s] (t : Fin s → G)
    (hprod : (List.ofFn t).prod = 1) (j : Fin s) :
    scottPrefixProd t j * t j = scottPrefixProd t (j + 1) := by
  rw [scottPrefixProd_mul_eq]
  rcases Nat.lt_or_ge (j.val + 1) s with hlt | hge
  · have hj1 : (j + 1).val = j.val + 1 := by
      have hs : 1 < s := by omega
      rw [Fin.val_add, show (1 : Fin s).val = 1 from Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hlt]
    rw [scottPrefixProd, hj1]
  · have heq : j.val + 1 = s := by omega
    have hj1 : j + 1 = 0 := by
      ext; rcases eq_or_ne s 1 with rfl | hs1
      · simp
      · have hs : 1 < s := by omega
        rw [Fin.val_add, show (1 : Fin s).val = 1 from Nat.mod_eq_of_lt hs, heq, Nat.mod_self,
          Fin.val_zero]
    rw [hj1, scottPrefixProd_zero, heq, List.take_of_length_le (by simp), hprod]

/-- Telescoping subgroup closure identity: the conjugates $p_j t_j p_j^{-1}$ generate the exact
same subgroup of $G$ as $\{t_0, \dots, t_{s-1}\}$. -/
theorem closure_range_conj_scottPrefixProd_eq [Group G] {s : ℕ} (t : Fin s → G) :
    Subgroup.closure
        (Set.range fun j : Fin s ↦ scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹) =
      Subgroup.closure (Set.range t) := by
  let S := Subgroup.closure
    (Set.range fun j : Fin s ↦ scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹)
  have htake_mem : ∀ k ≤ s, ((List.ofFn t).take k).prod ∈ S := by
    intro k hk; induction k with
    | zero => simp [S]
    | succ k ih =>
      let j : Fin s := ⟨k, hk⟩
      have hmul := S.mul_mem (Subgroup.subset_closure ⟨j, rfl⟩) (ih (Nat.le_of_succ_le hk))
      have hid : scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹ *
          ((List.ofFn t).take k).prod = ((List.ofFn t).take (k + 1)).prod := by
        rw [← scottPrefixProd_mul_eq t j]
        change scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹ * scottPrefixProd t j = _
        group
      rwa [hid] at hmul
  have hp_mem : ∀ j : Fin s, scottPrefixProd t j ∈ S :=
    fun j ↦ htake_mem j.val (Nat.le_of_lt j.isLt)
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨j, rfl⟩
    have hp : scottPrefixProd t j ∈ Subgroup.closure (Set.range t) :=
      Subgroup.list_prod_mem _ fun _ hx ↦
        Subgroup.subset_closure (List.mem_ofFn.mp (List.mem_of_mem_take hx))
    exact (Subgroup.closure (Set.range t)).mul_mem
      ((Subgroup.closure (Set.range t)).mul_mem hp (Subgroup.subset_closure ⟨j, rfl⟩))
      ((Subgroup.closure (Set.range t)).inv_mem hp)
  · rintro _ ⟨j, rfl⟩
    have hres := S.mul_mem (S.mul_mem (S.inv_mem (hp_mem j)) (Subgroup.subset_closure ⟨j, rfl⟩))
      (hp_mem j)
    have hid : (scottPrefixProd t j)⁻¹ * (scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹) *
        scottPrefixProd t j = t j := by group
    rwa [hid] at hres

end PrefixProducts

section ScottMaps

variable {R G V : Type*}

/-- Diagonal displacement map $v \mapsto (\delta_\rho(t_j)(v))_{j=0}^{s-1}$ from $V$ to $V^s$. -/
def scottDiagMap [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) : V →ₗ[R] (Fin s → V) :=
  LinearMap.pi fun j ↦ ρ.dispMap (t j)

/-- Definitional expansion of `Representation.scottDiagMap`. -/
theorem scottDiagMap_def [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) :
    ρ.scottDiagMap t = LinearMap.pi fun j ↦ ρ.dispMap (t j) := rfl

@[simp, grind =] theorem scottDiagMap_apply [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) (v : V) (j : Fin s) :
    ρ.scottDiagMap t v j = ρ.dispMap (t j) v := rfl

/-- The image of `Representation.scottDiagMap` lies in $\prod_j \mathrm{im}(\delta_\rho(t_j))$. -/
theorem scottDiagMap_mem_pi [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) (v : V) :
    ρ.scottDiagMap t v ∈ Submodule.pi Set.univ fun j ↦ LinearMap.range (ρ.dispMap (t j)) :=
  fun _ _ ↦ ⟨v, rfl⟩

/-- The kernel of `Representation.scottDiagMap` is $\bigcap_j V^{t_j}$. -/
theorem ker_scottDiagMap [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) :
    LinearMap.ker (ρ.scottDiagMap t) = ⨅ j : Fin s, ρ.fixedSubspace (t j) := by
  rw [scottDiagMap_def, LinearMap.ker_pi]; rfl

/-- When $\{t_0, \dots, t_{s-1}\}$ generates $G$, $\ker(\mathrm{scottDiagMap}_\rho(t)) = V^G$. -/
theorem ker_scottDiagMap_eq_invariants [CommRing R] [Group G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G)
    (hgen : Subgroup.closure (Set.range t) = ⊤) :
    LinearMap.ker (ρ.scottDiagMap t) = ρ.invariants := by
  ext v; rw [ker_scottDiagMap, Submodule.mem_iInf, mem_invariants_iff_of_closure_eq_top ρ hgen v]
  simp [mem_fixedSubspace_iff]

/-- Prefix-twisted summation map $w \mapsto \sum_{j=0}^{s-1} \rho(p_j)(w_j)$ from $V^s$ to $V$. -/
def scottSumMap [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) : (Fin s → V) →ₗ[R] V :=
  ∑ j : Fin s, ρ (scottPrefixProd t j) ∘ₗ LinearMap.proj j

/-- Definitional expansion of `Representation.scottSumMap`. -/
theorem scottSumMap_def [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) :
    ρ.scottSumMap t = ∑ j : Fin s, ρ (scottPrefixProd t j) ∘ₗ LinearMap.proj j := rfl

@[simp, grind =] theorem scottSumMap_apply [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) (w : Fin s → V) :
    ρ.scottSumMap t w = ∑ j : Fin s, ρ (scottPrefixProd t j) (w j) := by simp [scottSumMap_def]

/-- Telescoping identity: when $\prod_{j=0}^{s-1} t_j = 1$,
$\mathrm{scottSumMap}_\rho(t) \circ \mathrm{scottDiagMap}_\rho(t) = 0$. -/
theorem scottSumMap_comp_scottDiagMap [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) {s : ℕ} (t : Fin s → G) (hprod : (List.ofFn t).prod = 1) :
    ρ.scottSumMap t ∘ₗ ρ.scottDiagMap t = 0 := by
  cases s with
  | zero => ext v; simp
  | succ s =>
    ext v
    simp only [LinearMap.comp_apply, scottSumMap_apply, scottDiagMap_apply, dispMap_apply, map_sub,
      ← mul_apply_eq_comp, ← map_mul, LinearMap.zero_apply]
    have hterm : ∀ j : Fin (s + 1),
        ρ (scottPrefixProd t j * t j) v - ρ (scottPrefixProd t j) v =
          ρ (scottPrefixProd t (j + 1)) v - ρ (scottPrefixProd t j) v :=
      fun j ↦ by rw [scottPrefixProd_mul_eq_add_one t hprod j]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hshift : ∑ j : Fin (s + 1), ρ (scottPrefixProd t (j + 1)) v =
        ∑ j : Fin (s + 1), ρ (scottPrefixProd t j) v :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (s + 1))) fun j ↦ ρ (scottPrefixProd t j) v
    rw [hshift, sub_self]

/-- When $\{t_0, \dots, t_{s-1}\}$ generates $G$, the restriction of `Representation.scottSumMap` to
$\prod_j \mathrm{im}(\delta_\rho(t_j))$ has range `Coinvariants.ker ρ`. -/
theorem range_scottSumMap_comp_subtype_eq_coinvariantsKer [CommRing R] [Group G] [AddCommGroup V]
    [Module R V] (ρ : Representation R G V) {s : ℕ} (t : Fin s → G)
    (hgen : Subgroup.closure (Set.range t) = ⊤) :
    LinearMap.range
        (ρ.scottSumMap t ∘ₗ
          (Submodule.pi Set.univ fun j ↦ LinearMap.range (ρ.dispMap (t j))).subtype) =
      Coinvariants.ker ρ := by
  let M := Submodule.pi Set.univ fun j ↦ LinearMap.range (ρ.dispMap (t j))
  rw [coinvariantsKer_eq_iSup_range ρ ((closure_range_conj_scottPrefixProd_eq t).trans hgen)]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, scottSumMap_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    obtain ⟨x, hx⟩ := w.property j (Set.mem_univ j)
    refine Submodule.mem_iSup_of_mem _
      (Submodule.mem_iSup_of_mem ⟨j, rfl⟩ ⟨ρ (scottPrefixProd t j) x, ?_⟩)
    change ρ.dispMap (scottPrefixProd t j * t j * (scottPrefixProd t j)⁻¹)
      (ρ (scottPrefixProd t j) x) = _
    rw [dispMap_conj, LinearMap.comp_apply, LinearMap.comp_apply, inv_self_apply, hx]
  · refine iSup₂_le ?_
    rintro _ ⟨j, rfl⟩ _ ⟨x, rfl⟩
    let wFun : Fin s → V := Pi.single j (ρ.dispMap (t j) (ρ (scottPrefixProd t j)⁻¹ x))
    have hwM : wFun ∈ M := fun k _ ↦ by
      rcases eq_or_ne k j with rfl | hne
      · exact ⟨ρ (scottPrefixProd t k)⁻¹ x, by simp [wFun]⟩
      · exact ⟨0, by simp [wFun, hne]⟩
    refine ⟨⟨wFun, hwM⟩, ?_⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, scottSumMap_apply,
      Finset.sum_eq_single j (fun k _ hne ↦ by simp [wFun, hne]) (fun hj ↦ by simp at hj)]
    simp [wFun, dispMap_def]

end ScottMaps

section ScottTheorem

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] [Module.Finite K V]

private def piRangeLinearEquiv (ρ : Representation K G V) {s : ℕ} (t : Fin s → G) :
    (Submodule.pi Set.univ fun j ↦ LinearMap.range (ρ.dispMap (t j))) ≃ₗ[K]
      ((j : Fin s) → LinearMap.range (ρ.dispMap (t j))) where
  toFun x j := ⟨x.val j, x.property j (Set.mem_univ j)⟩
  invFun y := ⟨fun j ↦ (y j).val, fun j _ ↦ (y j).property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Subtype.ext rfl

private theorem scott_fixedCodim_sum_ge_of_closure_eq_top (ρ : Representation K G V) {s : ℕ}
    (t : Fin s → G) (hprod : (List.ofFn t).prod = 1)
    (hgen : Subgroup.closure (Set.range t) = ⊤) :
    ρ.groupFixedCodim + ρ.dualGroupFixedCodim ≤ ∑ j : Fin s, ρ.fixedCodim (t j) := by
  let M := Submodule.pi Set.univ fun j ↦ LinearMap.range (ρ.dispMap (t j))
  let f : V →ₗ[K] M := (ρ.scottDiagMap t).codRestrict M (ρ.scottDiagMap_mem_pi t)
  let g : M →ₗ[K] V := ρ.scottSumMap t ∘ₗ M.subtype
  have hkerf : LinearMap.ker f = ρ.invariants := by
    rw [LinearMap.ker_codRestrict, ρ.ker_scottDiagMap_eq_invariants t hgen]
  have hrangeg : LinearMap.range g = Coinvariants.ker ρ :=
    ρ.range_scottSumMap_comp_subtype_eq_coinvariantsKer t hgen
  have hfg : LinearMap.range f ≤ LinearMap.ker g := by
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (ρ.scottSumMap_comp_scottDiagMap t hprod) v)
  have hrankf : Module.finrank K (LinearMap.range f) + Module.finrank K ρ.invariants =
      Module.finrank K V := by rw [← hkerf]; exact f.finrank_range_add_finrank_ker
  have hrankg : Module.finrank K (Coinvariants.ker ρ) + Module.finrank K (LinearMap.ker g) =
      Module.finrank K M := by rw [← hrangeg]; exact g.finrank_range_add_finrank_ker
  have hle : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (LinearMap.ker g) :=
    Submodule.finrank_mono hfg
  have hM : Module.finrank K M = ∑ j : Fin s, ρ.fixedCodim (t j) := by
    rw [(piRangeLinearEquiv ρ t).finrank_eq, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun j _ ↦ (ρ.fixedCodim_eq_finrank_range_dispMap (t j)).symm
  have hinv := ρ.groupFixedCodim_add_finrank_invariants
  have hdual := ρ.dualGroupFixedCodim_eq_finrank_coinvariantsKer
  omega

/-- **Scott's Fixed-Point Codimension Theorem (subgroup-generated form)**: for any field $K$,
group $G$, finite-dimensional $K$-linear representation $(\rho, V)$, and tuple
$t : \mathrm{Fin}\,s \to G$ with $\prod_{j=0}^{s-1} t_j = 1$, writing
$H = \langle t_0, \dots, t_{s-1} \rangle \le G$, one has
$\mathrm{codim}_K(V^H) + \mathrm{codim}_K((V^*)^H) \le
\sum_{j=0}^{s-1} \mathrm{codim}_K(V^{t_j})$. -/
theorem scott_fixedCodim_sum_ge_restrict (ρ : Representation K G V) {s : ℕ} (t : Fin s → G)
    (hprod : (List.ofFn t).prod = 1) :
    groupFixedCodim (ρ.comp (Subgroup.closure (Set.range t)).subtype) +
        dualGroupFixedCodim (ρ.comp (Subgroup.closure (Set.range t)).subtype) ≤
      ∑ j : Fin s, ρ.fixedCodim (t j) := by
  let H := Subgroup.closure (Set.range t)
  let tH : Fin s → H := fun j ↦ ⟨t j, Subgroup.subset_closure ⟨j, rfl⟩⟩
  have hprodH : (List.ofFn tH).prod = 1 := by
    apply H.subtype_injective; rw [map_list_prod, List.map_ofFn, map_one]; exact hprod
  have hgenH : Subgroup.closure (Set.range tH) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro ⟨x, hx⟩
    induction hx using Subgroup.closure_induction with
    | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact Subgroup.subset_closure ⟨j, rfl⟩
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ hx hy => exact Subgroup.mul_mem _ hx hy
    | inv _ _ hx => exact Subgroup.inv_mem _ hx
  have hcodim : ∀ j : Fin s, fixedCodim (ρ.comp H.subtype) (tH j) = ρ.fixedCodim (t j) :=
    fun _ ↦ rfl
  have hbound := scott_fixedCodim_sum_ge_of_closure_eq_top (ρ.comp H.subtype) tH hprodH hgenH
  simpa only [hcodim] using hbound

/-- **Scott's Fixed-Point Codimension Theorem**: for any field $K$, group $G$, finite-dimensional
$K$-linear representation $(\rho, V)$, and generating tuple $t : \mathrm{Fin}\,s \to G$ with
$\prod_{j=0}^{s-1} t_j = 1$ and $\langle t_0, \dots, t_{s-1} \rangle = G$,
$\mathrm{codim}_K(V^G) + \mathrm{codim}_K((V^*)^G) \le
\sum_{j=0}^{s-1} \mathrm{codim}_K(V^{t_j})$. -/
theorem scott_fixedCodim_sum_ge (ρ : Representation K G V) {s : ℕ} (t : Fin s → G)
    (hprod : (List.ofFn t).prod = 1) (hgen : Subgroup.closure (Set.range t) = ⊤) :
    ρ.groupFixedCodim + ρ.dualGroupFixedCodim ≤ ∑ j : Fin s, ρ.fixedCodim (t j) := by
  have hsurj : Function.Surjective (Subgroup.closure (Set.range t)).subtype :=
    fun g ↦ ⟨⟨g, hgen ▸ Subgroup.mem_top g⟩, rfl⟩
  have h := ρ.scott_fixedCodim_sum_ge_restrict t hprod
  rwa [groupFixedCodim_comp_of_surjective ρ _ hsurj,
    dualGroupFixedCodim_comp_of_surjective ρ _ hsurj] at h

end ScottTheorem

/-! ### Fuchsian generating vector specializations and non-generation obstructions -/

section FuchsianAndObstructions

open PaperLib (FuchsianSignature FuchsianGeneratingVector)
open scoped commutatorElement

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- **General-genus Fuchsian specialization of Scott's Theorem (relator form)**: if a Fuchsian
generator vector $v = (a_i; b_i; c_j)$ of signature $\sigma = (g_0; [m_1, \dots, m_r])$ generates
$G$ and satisfies $P_{\mathrm{long}}(v) = 1$, then
$\mathrm{codim}_K(V^G) + \mathrm{codim}_K((V^*)^G) \le
2 \sum_{i=1}^{g_0} (\mathrm{codim}_K(V^{a_i}) + \mathrm{codim}_K(V^{b_i})) +
\sum_{j=1}^r \mathrm{codim}_K(V^{c_j})$. -/
theorem scott_fixedCodim_sum_ge_of_longProd (ρ : Representation K G V) {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hlong : v.longProd = 1) (hgen : v.GeneratesGroup) :
    ρ.groupFixedCodim + ρ.dualGroupFixedCodim ≤
      2 * ∑ i : Fin σ.orbitGenus, (ρ.fixedCodim (v.a i) + ρ.fixedCodim (v.b i)) +
        ∑ j : Fin σ.branchPeriods.length, ρ.fixedCodim (v.c j) := by
  let blocks : List (List G) :=
    List.ofFn fun i : Fin σ.orbitGenus ↦ [v.a i, v.b i, (v.a i)⁻¹, (v.b i)⁻¹]
  let L : List G := blocks.flatten ++ List.ofFn v.c
  let t : Fin L.length → G := fun k ↦ L[k]
  have hL : List.ofFn t = L := List.ofFn_getElem (xs := L)
  have hprod : (List.ofFn t).prod = 1 := by
    rw [hL]
    have hcomm : blocks.map List.prod = List.ofFn fun i : Fin σ.orbitGenus ↦ ⁅v.a i, v.b i⁆ := by
      simp only [blocks, List.map_ofFn]; congr 1; ext i; simp [commutatorElement_def, mul_assoc]
    calc L.prod = blocks.flatten.prod * (List.ofFn v.c).prod := List.prod_append
      _ = (blocks.map List.prod).prod * (List.ofFn v.c).prod := by rw [List.prod_flatten]
      _ = v.hyperbolicProd * v.branchProd := by
        rw [hcomm, ← v.hyperbolicProd_def, ← v.branchProd_def]
      _ = 1 := by rw [← v.longProd_def, hlong]
  have hgen_t : Subgroup.closure (Set.range t) = ⊤ := by
    rw [FuchsianGeneratingVector.generatesGroup_iff] at hgen
    refine top_unique (hgen ▸ (Subgroup.closure_le _).mpr fun x hx ↦ Subgroup.subset_closure ?_)
    have hxL : x ∈ L := by
      rw [v.mem_generatorSet_iff] at hx
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact List.mem_append_left _ (List.mem_flatten.mpr
          ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
      · exact List.mem_append_left _ (List.mem_flatten.mpr
          ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩)
      · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hxL
    exact ⟨⟨k, hk⟩, rfl⟩
  have hscott := ρ.scott_fixedCodim_sum_ge t hprod hgen_t
  have hmap_sum : (L.map ρ.fixedCodim).sum = ∑ k : Fin L.length, ρ.fixedCodim (t k) := by
    calc (L.map ρ.fixedCodim).sum = ((List.ofFn t).map ρ.fixedCodim).sum := by rw [hL]
      _ = (List.ofFn fun k ↦ ρ.fixedCodim (t k)).sum := by rw [List.map_ofFn]; rfl
      _ = ∑ k : Fin L.length, ρ.fixedCodim (t k) := List.sum_ofFn
  have hsum : ∑ k : Fin L.length, ρ.fixedCodim (t k) =
      2 * ∑ i : Fin σ.orbitGenus, (ρ.fixedCodim (v.a i) + ρ.fixedCodim (v.b i)) +
        ∑ j : Fin σ.branchPeriods.length, ρ.fixedCodim (v.c j) := by
    rw [← hmap_sum]
    simp only [L, List.map_append, List.sum_append, List.map_flatten, List.sum_flatten,
      Function.comp_def, blocks, List.map_ofFn]
    have hterm : ∀ i : Fin σ.orbitGenus,
        ([v.a i, v.b i, (v.a i)⁻¹, (v.b i)⁻¹].map ρ.fixedCodim).sum =
          2 * (ρ.fixedCodim (v.a i) + ρ.fixedCodim (v.b i)) := fun i ↦ by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, fixedCodim_inv]
      omega
    simp_rw [hterm, List.sum_ofFn, Finset.mul_sum]
  exact hsum ▸ hscott

/-- **Fuchsian Generating Vector Specialization of Scott's Theorem**: for any cocompact Fuchsian
signature $\sigma = (g_0; [m_1, \dots, m_r])$ ($g_0 \ge 0$) and any Fuchsian generating vector $v$,
$\mathrm{codim}_K(V^G) + \mathrm{codim}_K((V^*)^G) \le
2 \sum_{i=1}^{g_0} (\mathrm{codim}_K(V^{a_i}) + \mathrm{codim}_K(V^{b_i})) +
\sum_{j=1}^r \mathrm{codim}_K(V^{c_j})$. -/
theorem scott_fixedCodim_sum_ge_of_fuchsianVector (ρ : Representation K G V)
    {σ : FuchsianSignature} (v : FuchsianGeneratingVector G σ) (hv : v.IsGeneratingVector) :
    ρ.groupFixedCodim + ρ.dualGroupFixedCodim ≤
      2 * ∑ i : Fin σ.orbitGenus, (ρ.fixedCodim (v.a i) + ρ.fixedCodim (v.b i)) +
        ∑ j : Fin σ.branchPeriods.length, ρ.fixedCodim (v.c j) :=
  ρ.scott_fixedCodim_sum_ge_of_longProd v hv.longProd_eq_one hv.generatesGroup

/-- **Scott non-generation obstruction (tuple form)**: a product-$1$ tuple
$t : \mathrm{Fin}\,s \to G$ with $\sum_j \mathrm{codim}_K(V^{t_j}) < \mathrm{codim}_K(V^G) +
\mathrm{codim}_K((V^*)^G)$ cannot generate $G$. -/
theorem not_generatesGroup_of_scott_lt (ρ : Representation K G V) {s : ℕ} (t : Fin s → G)
    (hprod : (List.ofFn t).prod = 1)
    (hlt : ∑ j : Fin s, ρ.fixedCodim (t j) < ρ.groupFixedCodim + ρ.dualGroupFixedCodim) :
    Subgroup.closure (Set.range t) ≠ ⊤ := fun hgen ↦ by
  have hle := ρ.scott_fixedCodim_sum_ge t hprod hgen; omega

/-- **Scott obstruction to genus-zero Fuchsian generating vectors**: if
$\sum_{j=1}^r d_j < \mathrm{codim}_K(V^G) + \mathrm{codim}_K((V^*)^G)$, then no genus-zero
Fuchsian generating vector $v$ for $G$ satisfies $\mathrm{codim}_K(V^{c_j}) \le d_j$ for all
$j$. -/
theorem not_exists_isGeneratingVector_of_scott_lt (ρ : Representation K G V)
    {σ : FuchsianSignature} (h0 : σ.orbitGenus = 0)
    (d : Fin σ.branchPeriods.length → ℕ)
    (hlt : ∑ j : Fin σ.branchPeriods.length, d j < ρ.groupFixedCodim + ρ.dualGroupFixedCodim) :
    ¬ ∃ v : FuchsianGeneratingVector G σ, v.IsGeneratingVector ∧
      ∀ j : Fin σ.branchPeriods.length, ρ.fixedCodim (v.c j) ≤ d j := by
  rintro ⟨v, hv, hd⟩
  have hscott := ρ.scott_fixedCodim_sum_ge_of_fuchsianVector v hv
  have hhyp : ∑ i : Fin σ.orbitGenus, (ρ.fixedCodim (v.a i) + ρ.fixedCodim (v.b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ False.elim (Nat.not_lt_zero i.val (h0 ▸ i.isLt))
  rw [hhyp, mul_zero, zero_add] at hscott
  have hsum : ∑ j : Fin σ.branchPeriods.length, ρ.fixedCodim (v.c j) ≤
      ∑ j : Fin σ.branchPeriods.length, d j := Finset.sum_le_sum fun j _ ↦ hd j
  omega

/-- **Scott conjugacy-class obstruction to genus-zero generation**: given target elements
$g_1, \dots, g_r \in G$ with $\sum_{j=1}^r \mathrm{codim}_K(V^{g_j}) < \mathrm{codim}_K(V^G) +
\mathrm{codim}_K((V^*)^G)$, no genus-zero Fuchsian generating vector for $G$ has branch
generators conjugate to $(g_1, \dots, g_r)$. -/
theorem not_exists_isConj_of_scott_lt (ρ : Representation K G V) {σ : FuchsianSignature}
    (h0 : σ.orbitGenus = 0) (g : Fin σ.branchPeriods.length → G)
    (hlt : ∑ j : Fin σ.branchPeriods.length, ρ.fixedCodim (g j) <
      ρ.groupFixedCodim + ρ.dualGroupFixedCodim) :
    ¬ ∃ v : FuchsianGeneratingVector G σ, v.IsGeneratingVector ∧
      ∀ j : Fin σ.branchPeriods.length, IsConj (g j) (v.c j) := by
  rintro ⟨v, hv, hconj⟩
  refine ρ.not_exists_isGeneratingVector_of_scott_lt h0 (fun j ↦ ρ.fixedCodim (g j)) hlt
    ⟨v, hv, fun j ↦ by rw [ρ.fixedCodim_eq_of_isConj (hconj j)]⟩

end FuchsianAndObstructions

/-! ### Sharpness and modular witnesses on $S_3$ -/

section PermFinThreeWitness

/-- Permutation representation of $\mathrm{Perm}(\mathrm{Fin}\,3)$ on $R^3$ by coordinate
permutation $(g \cdot v)_i = v_{g^{-1}(i)}$. -/
def permFinThreeRep (R : Type*) [CommSemiring R] :
    Representation R (Equiv.Perm (Fin 3)) (Fin 3 → R) where
  toFun g :=
    { toFun := fun v i ↦ v (g⁻¹ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; simp
  map_mul' g₁ g₂ := by ext v i; simp [mul_inv_rev]

/-- Definitional expansion of `Representation.permFinThreeRep`. -/
theorem permFinThreeRep_def (R : Type*) [CommSemiring R] (g : Equiv.Perm (Fin 3)) :
    permFinThreeRep R g =
      { toFun := fun v i ↦ v (g⁻¹ i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =] theorem permFinThreeRep_apply (R : Type*) [CommSemiring R]
    (g : Equiv.Perm (Fin 3)) (v : Fin 3 → R) (i : Fin 3) :
    permFinThreeRep R g v i = v (g⁻¹ i) := rfl

/-- Trace-zero hyperplane $\{v \in R^3 \mid v_0 + v_1 + v_2 = 0\} \le R^3$. -/
def permFinThreeTraceZero (R : Type*) [CommRing R] : Submodule R (Fin 3 → R) where
  carrier := {v : Fin 3 → R | ∑ i : Fin 3, v i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢; simp [Finset.sum_add_distrib, hu, hv]
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢; simp [← Finset.mul_sum, hv]

/-- Definitional expansion of `Representation.permFinThreeTraceZero`. -/
theorem permFinThreeTraceZero_def (R : Type*) [CommRing R] :
    (permFinThreeTraceZero R : Set (Fin 3 → R)) = {v : Fin 3 → R | ∑ i : Fin 3, v i = 0} := rfl

@[simp, grind =] theorem mem_permFinThreeTraceZero_iff (R : Type*) [CommRing R] (v : Fin 3 → R) :
    v ∈ permFinThreeTraceZero R ↔ ∑ i : Fin 3, v i = 0 := Iff.rfl

/-- Over any nontrivial commutative ring, `permFinThreeTraceZero R` is nontrivial. -/
instance instNontrivialPermFinThreeTraceZero (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (permFinThreeTraceZero R) := by
  refine ⟨0, ⟨![1, -1, 0], by simp [Fin.sum_univ_three]⟩, fun h ↦ ?_⟩
  have h0 : (0 : Fin 3 → R) 0 = (![1, -1, 0] : Fin 3 → R) 0 := congrFun (congrArg Subtype.val h) 0
  simp at h0

/-- Standard $2$-dimensional representation of $\mathrm{Perm}(\mathrm{Fin}\,3)$ on
`permFinThreeTraceZero R`. -/
def permFinThreeStdRep (R : Type*) [CommRing R] :
    Representation R (Equiv.Perm (Fin 3)) (permFinThreeTraceZero R) :=
  (permFinThreeRep R).subrepresentation (permFinThreeTraceZero R) fun g v hv ↦ by
    rw [Submodule.mem_comap, mem_permFinThreeTraceZero_iff]
    rw [mem_permFinThreeTraceZero_iff] at hv
    change ∑ i : Fin 3, v (g⁻¹ i) = 0; rwa [Equiv.sum_comp g⁻¹ v]

@[simp, grind =] theorem coe_permFinThreeStdRep_apply (R : Type*) [CommRing R]
    (g : Equiv.Perm (Fin 3)) (v : permFinThreeTraceZero R) (i : Fin 3) :
    (permFinThreeStdRep R g v : Fin 3 → R) i = (v : Fin 3 → R) (g⁻¹ i) := rfl

/-- The trace-zero hyperplane has dimension $2$ over any field $K$. -/
theorem finrank_permFinThreeTraceZero (K : Type*) [Field K] :
    Module.finrank K (permFinThreeTraceZero K) = 2 := by
  let sMap : (Fin 3 → K) →ₗ[K] K := ∑ i : Fin 3, LinearMap.proj i
  have hsMap : ∀ v : Fin 3 → K, sMap v = ∑ i : Fin 3, v i := fun v ↦ by simp [sMap]
  have hker : LinearMap.ker sMap = permFinThreeTraceZero K := by ext v; simp [hsMap]
  have hsurj : Function.Surjective sMap := fun c ↦
    ⟨![c, 0, 0], by simp [hsMap, Fin.sum_univ_three]⟩
  have hsum := sMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_self,
    hker] at hsum
  omega

/-- Over any field $K$ with $3 \ne 0$, `finRotate 3` acts fixed-point-freely on
`permFinThreeTraceZero K`. -/
theorem fixedSubspace_finRotate_permFinThreeStdRep {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).fixedSubspace (finRotate 3) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext <| funext fun i ↦ ?_
  rw [mem_fixedSubspace_iff] at hv
  have h0 := congrFun (congrArg Subtype.val hv) 0
  have h1 := congrFun (congrArg Subtype.val hv) 1
  have h2 := congrFun (congrArg Subtype.val hv) 2
  have hi0 : (finRotate 3)⁻¹ 0 = 2 := by decide
  have hi1 : (finRotate 3)⁻¹ 1 = 0 := by decide
  have hi2 : (finRotate 3)⁻¹ 2 = 1 := by decide
  simp only [coe_permFinThreeStdRep_apply, hi0, hi1, hi2] at h0 h1 h2
  have hsum : (v : Fin 3 → K) 0 + (v : Fin 3 → K) 1 + (v : Fin 3 → K) 2 = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using
        (mem_permFinThreeTraceZero_iff K v.val).mp v.property
  have h3v : (3 : K) * (v : Fin 3 → K) 0 = 0 := by
    calc (3 : K) * (v : Fin 3 → K) 0 =
        (v : Fin 3 → K) 0 + (v : Fin 3 → K) 0 + (v : Fin 3 → K) 0 := by ring
      _ = (v : Fin 3 → K) 0 + (v : Fin 3 → K) 1 + (v : Fin 3 → K) 2 := by rw [← h1, h0]
      _ = 0 := hsum
  have hv0 : (v : Fin 3 → K) 0 = 0 := (mul_eq_zero.mp h3v).resolve_left h3
  have hv1 : (v : Fin 3 → K) 1 = 0 := h1.symm.trans hv0
  have hv2 : (v : Fin 3 → K) 2 = 0 := h0.trans hv0
  fin_cases i <;> simp [hv0, hv1, hv2]

@[simp] theorem invariants_permFinThreeStdRep {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).invariants = ⊥ :=
  eq_bot_iff.mpr fun v hv ↦ by
    rw [← fixedSubspace_finRotate_permFinThreeStdRep h3, mem_fixedSubspace_iff]; exact hv _

/-- Over any field $K$ with $3 \ne 0$, `(permFinThreeStdRep K).groupFixedCodim = 2`. -/
theorem groupFixedCodim_permFinThreeStdRep {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).groupFixedCodim = 2 := by
  rw [groupFixedCodim_def, invariants_permFinThreeStdRep h3, finrank_bot,
    finrank_permFinThreeTraceZero, Nat.sub_zero]

/-- Over any field $K$ with $3 \ne 0$, `(permFinThreeStdRep K).fixedCodim (finRotate 3) = 2`. -/
theorem fixedCodim_finRotate_permFinThreeStdRep {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).fixedCodim (finRotate 3) = 2 := by
  rw [fixedCodim_def, fixedSubspace_finRotate_permFinThreeStdRep h3, finrank_bot,
    finrank_permFinThreeTraceZero, Nat.sub_zero]

/-- Over any field $K$ with $3 \ne 0$, `dualGroupFixedCodim (permFinThreeStdRep K) = 2`. -/
theorem dualGroupFixedCodim_permFinThreeStdRep {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).dualGroupFixedCodim = 2 := by
  have hle : LinearMap.range ((permFinThreeStdRep K).dispMap (finRotate 3)) ≤
      Coinvariants.ker (permFinThreeStdRep K) := by
    rintro _ ⟨v, rfl⟩; exact Coinvariants.sub_mem_ker (finRotate 3) v
  have h1 := Submodule.finrank_mono hle
  have h2 : Module.finrank K (LinearMap.range ((permFinThreeStdRep K).dispMap (finRotate 3))) =
      2 := by rw [← fixedCodim_eq_finrank_range_dispMap, fixedCodim_finRotate_permFinThreeStdRep h3]
  have h3le : Module.finrank K (Coinvariants.ker (permFinThreeStdRep K)) ≤ 2 := by
    simpa [finrank_permFinThreeTraceZero] using
      Submodule.finrank_le (Coinvariants.ker (permFinThreeStdRep K))
  rw [dualGroupFixedCodim_eq_finrank_coinvariantsKer]; omega

/-- Over any field $K$, `Equiv.swap 0 1` has `fixedCodim = 1` on `permFinThreeStdRep K`. -/
theorem fixedCodim_swap_zero_one_permFinThreeStdRep (K : Type*) [Field K] :
    (permFinThreeStdRep K).fixedCodim (Equiv.swap 0 1) = 1 := by
  let v₀ : permFinThreeTraceZero K := ⟨![1, 1, -2], by
    rw [mem_permFinThreeTraceZero_iff, Fin.sum_univ_three]; norm_num⟩
  have hv₀_mem : v₀ ∈ (permFinThreeStdRep K).fixedSubspace (Equiv.swap 0 1) := by
    rw [mem_fixedSubspace_iff]; ext i
    have hsw : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
    fin_cases i
    · simp [v₀]
    · simp [v₀]
    · simp [v₀, hsw]
  have hv₀_ne :
      (⟨v₀, hv₀_mem⟩ : (permFinThreeStdRep K).fixedSubspace (Equiv.swap 0 1)) ≠ 0 := by
    intro h0
    have hc : (v₀ : Fin 3 → K) 0 = 0 := congrFun (congrArg Subtype.val (congrArg Subtype.val h0)) 0
    simp [v₀] at hc
  have hfin1 : Module.finrank K ((permFinThreeStdRep K).fixedSubspace (Equiv.swap 0 1)) = 1 := by
    refine finrank_eq_one ⟨v₀, hv₀_mem⟩ hv₀_ne fun w ↦ ⟨(w.val : Fin 3 → K) 0, ?_⟩
    apply Subtype.ext; apply Subtype.ext; funext i
    have hw_fix := (mem_fixedSubspace_iff _ _ _).mp w.property
    have h01 : (w.val : Fin 3 → K) 1 = (w.val : Fin 3 → K) 0 := by
      simpa using congrFun (congrArg Subtype.val hw_fix) 0
    have htr : (w.val : Fin 3 → K) 0 + (w.val : Fin 3 → K) 1 + (w.val : Fin 3 → K) 2 = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using
        (mem_permFinThreeTraceZero_iff K (w.val : Fin 3 → K)).mp w.val.property
    have h02 : (w.val : Fin 3 → K) 2 = -((2 : K) * (w.val : Fin 3 → K) 0) := by
      calc (w.val : Fin 3 → K) 2 = -((w.val : Fin 3 → K) 0 + (w.val : Fin 3 → K) 1) :=
          eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using htr)
        _ = -((2 : K) * (w.val : Fin 3 → K) 0) := by rw [h01, two_mul]
    fin_cases i
    · simp [v₀]
    · simp [v₀, h01]
    · simp [v₀, h02, mul_comm]
  rw [fixedCodim_def, finrank_permFinThreeTraceZero, hfin1]

/-- Over any field $K$, `Equiv.swap 1 2` has `fixedCodim = 1` on `permFinThreeStdRep K`. -/
theorem fixedCodim_swap_one_two_permFinThreeStdRep (K : Type*) [Field K] :
    (permFinThreeStdRep K).fixedCodim (Equiv.swap 1 2) = 1 := by
  have hconj : IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2) :=
    isConj_iff.mpr ⟨finRotate 3, by decide⟩
  rw [← (permFinThreeStdRep K).fixedCodim_eq_of_isConj hconj,
    fixedCodim_swap_zero_one_permFinThreeStdRep]

/-- Sharpness triple $((0\,1), (1\,2), ((0\,1)(1\,2))^{-1})$ generating
$\mathrm{Perm}(\mathrm{Fin}\,3)$ with product $1$. -/
def permFinThreeSharpGen : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹]

/-- Definitional expansion of `Representation.permFinThreeSharpGen`. -/
theorem permFinThreeSharpGen_def :
    permFinThreeSharpGen =
      ![Equiv.swap 0 1, Equiv.swap 1 2, (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹] := rfl

@[simp, grind =] theorem permFinThreeSharpGen_zero :
    permFinThreeSharpGen 0 = Equiv.swap 0 1 := rfl

@[simp, grind =] theorem permFinThreeSharpGen_one :
    permFinThreeSharpGen 1 = Equiv.swap 1 2 := rfl

@[simp, grind =] theorem permFinThreeSharpGen_two :
    permFinThreeSharpGen 2 = (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := rfl

private theorem prod_permFinThreeSharpGen : (List.ofFn permFinThreeSharpGen).prod = 1 := by decide

private theorem closure_permFinThreeSharpGen :
    Subgroup.closure (Set.range permFinThreeSharpGen) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro σ
  have h0 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.closure (Set.range permFinThreeSharpGen) :=
    Subgroup.subset_closure ⟨0, rfl⟩
  have h1 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.closure (Set.range permFinThreeSharpGen) :=
    Subgroup.subset_closure ⟨1, rfl⟩
  have h02 : Equiv.swap (0 : Fin 3) 2 ∈ Subgroup.closure (Set.range permFinThreeSharpGen) := by
    rw [show Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 by decide]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h0 h1) h0
  have hrot : finRotate 3 ∈ Subgroup.closure (Set.range permFinThreeSharpGen) := by
    rw [show finRotate 3 = Equiv.swap 0 1 * Equiv.swap 1 2 by decide]
    exact Subgroup.mul_mem _ h0 h1
  rcases Equiv.Perm.fin_three_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [Subgroup.one_mem _, h0, h1, h02, hrot, Subgroup.inv_mem _ hrot]

private theorem scott_permFinThreeStdRep_eq_of_three_ne_zero {K : Type*} [Field K]
    (h3 : (3 : K) ≠ 0) :
    (permFinThreeStdRep K).groupFixedCodim + (permFinThreeStdRep K).dualGroupFixedCodim =
      ∑ j : Fin 3, (permFinThreeStdRep K).fixedCodim (permFinThreeSharpGen j) ∧
      (permFinThreeStdRep K).groupFixedCodim + (permFinThreeStdRep K).dualGroupFixedCodim = 4 := by
  have hrot : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ = (finRotate 3)⁻¹ := by decide
  have h2 : (permFinThreeStdRep K).fixedCodim (permFinThreeSharpGen 2) = 2 := by
    rw [permFinThreeSharpGen_two, hrot, fixedCodim_inv, fixedCodim_finRotate_permFinThreeStdRep h3]
  have hscott := (permFinThreeStdRep K).scott_fixedCodim_sum_ge
    permFinThreeSharpGen prod_permFinThreeSharpGen closure_permFinThreeSharpGen
  have hlhs :
      (permFinThreeStdRep K).groupFixedCodim + (permFinThreeStdRep K).dualGroupFixedCodim = 4 := by
    rw [groupFixedCodim_permFinThreeStdRep h3, dualGroupFixedCodim_permFinThreeStdRep h3]
  have hrhs :
      ∑ j : Fin 3, (permFinThreeStdRep K).fixedCodim (permFinThreeSharpGen j) = 4 := by
    rw [Fin.sum_univ_three, permFinThreeSharpGen_zero, permFinThreeSharpGen_one,
      fixedCodim_swap_zero_one_permFinThreeStdRep, fixedCodim_swap_one_two_permFinThreeStdRep, h2]
  exact ⟨le_antisymm hscott (by omega), hlhs⟩

/-- **Rational sharpness witness for Scott's Theorem**: on `permFinThreeStdRep ℚ` and
`permFinThreeSharpGen`, Scott's inequality holds with exact equality $2 + 2 = 4 = 1 + 1 + 2$. -/
theorem scott_fixedCodim_permFinThreeStdRep_eq :
    (permFinThreeStdRep ℚ).groupFixedCodim + (permFinThreeStdRep ℚ).dualGroupFixedCodim =
      ∑ j : Fin 3, (permFinThreeStdRep ℚ).fixedCodim (permFinThreeSharpGen j) ∧
      (permFinThreeStdRep ℚ).groupFixedCodim + (permFinThreeStdRep ℚ).dualGroupFixedCodim = 4 :=
  scott_permFinThreeStdRep_eq_of_three_ne_zero (by norm_num)

/-- **Modular characteristic-$2$ sharpness witness for Scott's Theorem**: over $K = \mathbb{F}_2$
where $\lvert \mathrm{Perm}(\mathrm{Fin}\,3) \rvert = 6 = 0$ (non-semisimple),
`permFinThreeStdRep (ZMod 2)` satisfies Scott's theorem and attains exact equality
$2 + 2 = 4 = 1 + 1 + 2$ on `permFinThreeSharpGen`. -/
theorem scott_fixedCodim_permFinThreeStdRep_zmodTwo_eq :
    (Fintype.card (Equiv.Perm (Fin 3)) : ZMod 2) = 0 ∧
      (permFinThreeStdRep (ZMod 2)).groupFixedCodim +
        (permFinThreeStdRep (ZMod 2)).dualGroupFixedCodim =
      ∑ j : Fin 3, (permFinThreeStdRep (ZMod 2)).fixedCodim (permFinThreeSharpGen j) ∧
      (permFinThreeStdRep (ZMod 2)).groupFixedCodim +
        (permFinThreeStdRep (ZMod 2)).dualGroupFixedCodim = 4 :=
  ⟨by decide, scott_permFinThreeStdRep_eq_of_three_ne_zero (by decide)⟩

/-- Non-generating product-$1$ triple $((0\,1), (0\,1), 1)$ in $\mathrm{Perm}(\mathrm{Fin}\,3)$
whose fixed-point codimensions sum to $1 + 1 + 0 = 2 < 4$. -/
def permFinThreeNonGen : Fin 3 → Equiv.Perm (Fin 3) := ![Equiv.swap 0 1, Equiv.swap 0 1, 1]

/-- Definitional expansion of `Representation.permFinThreeNonGen`. -/
theorem permFinThreeNonGen_def :
    permFinThreeNonGen = ![Equiv.swap 0 1, Equiv.swap 0 1, 1] := rfl

@[simp, grind =] theorem permFinThreeNonGen_zero : permFinThreeNonGen 0 = Equiv.swap 0 1 := rfl

@[simp, grind =] theorem permFinThreeNonGen_one : permFinThreeNonGen 1 = Equiv.swap 0 1 := rfl

@[simp, grind =] theorem permFinThreeNonGen_two : permFinThreeNonGen 2 = 1 := rfl

/-- **Scott non-generation obstruction witness**: `permFinThreeNonGen` has product $1$
and codimension sum $2 < 4$ on `permFinThreeStdRep ℚ`, hence cannot generate
$\mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem not_generatesGroup_permFinThreeNonGen :
    Subgroup.closure (Set.range permFinThreeNonGen) ≠ ⊤ := by
  have hprod : (List.ofFn permFinThreeNonGen).prod = 1 := by decide
  have hlt : ∑ j : Fin 3, (permFinThreeStdRep ℚ).fixedCodim (permFinThreeNonGen j) <
      (permFinThreeStdRep ℚ).groupFixedCodim + (permFinThreeStdRep ℚ).dualGroupFixedCodim := by
    rw [Fin.sum_univ_three, permFinThreeNonGen_zero, permFinThreeNonGen_one,
      permFinThreeNonGen_two, fixedCodim_swap_zero_one_permFinThreeStdRep, fixedCodim_one,
      scott_fixedCodim_permFinThreeStdRep_eq.2]
    omega
  exact (permFinThreeStdRep ℚ).not_generatesGroup_of_scott_lt permFinThreeNonGen hprod hlt

/-- **Scott conjugacy-class obstruction witness**: no genus-zero $3$-branch Fuchsian generating
vector of $\mathrm{Perm}(\mathrm{Fin}\,3)$ has all three branch generators conjugate to
$(0\,1)$, because their codimension sum is $1 + 1 + 1 = 3 < 4$. -/
theorem not_exists_permFinThree_isConj_triple_transposition {σ : PaperLib.FuchsianSignature}
    (h0 : σ.orbitGenus = 0) (hlen : σ.branchPeriods.length = 3) :
    ¬ ∃ v : PaperLib.FuchsianGeneratingVector (Equiv.Perm (Fin 3)) σ, v.IsGeneratingVector ∧
      ∀ j : Fin σ.branchPeriods.length, IsConj (Equiv.swap (0 : Fin 3) 1) (v.c j) := by
  have hlt : ∑ _j : Fin σ.branchPeriods.length,
        (permFinThreeStdRep ℚ).fixedCodim (Equiv.swap (0 : Fin 3) 1) <
      (permFinThreeStdRep ℚ).groupFixedCodim + (permFinThreeStdRep ℚ).dualGroupFixedCodim := by
    rw [fixedCodim_swap_zero_one_permFinThreeStdRep, Finset.sum_const, Finset.card_fin, hlen,
      smul_eq_mul, mul_one, scott_fixedCodim_permFinThreeStdRep_eq.2]
    omega
  exact (permFinThreeStdRep ℚ).not_exists_isConj_of_scott_lt h0 _ hlt

end PermFinThreeWitness

/-! ### 5. Nontrivial irreducible specialization and sharpness counterexamples -/

section NontrivialIrreducibleScott

variable {K G U : Type*} [Field K] [Group G] [AddCommGroup U] [Module K U]

/-- Over any field $K$ and group $G$, a nontrivial irreducible $K$-linear representation
($\exists g \in G,\, \rho(g) \neq \mathrm{id}_U$) has zero invariant subspace $U^G = \bot$. -/
theorem invariants_eq_bot_of_isIrreducible_of_nontrivial (ρ : Representation K G U)
    [Representation.IsIrreducible ρ] (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    ρ.invariants = ⊥ :=
  IsIrreducible.invariants_eq_bot inferInstance fun htriv ↦ by
    obtain ⟨g, hg⟩ := hnt
    exact hg (by rw [htriv]; rfl)

/-- Over any field $K$ and group $G$, a nontrivial irreducible $K$-linear representation
($\exists g \in G,\, \rho(g) \neq \mathrm{id}_U$) has zero dual invariant subspace
$(U^*)^G = \bot$. -/
theorem dual_invariants_eq_bot_of_isIrreducible_of_nontrivial (ρ : Representation K G U)
    [Representation.IsIrreducible ρ] (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    ρ.dual.invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun φ hφ ↦ by_contra fun hφ0 ↦ ?_
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker φ
      apply_mem_toSubmodule := fun g x hx ↦ LinearMap.mem_ker.mpr <|
        (TauCeti.Representation.apply_of_mem_invariants_dual hφ g x).trans
          (LinearMap.mem_ker.mp hx) }
  have hW_ne_top : W ≠ ⊤ := fun htop ↦ hφ0 <| LinearMap.ker_eq_top.mp <|
    congrArg Subrepresentation.toSubmodule htop
  have hker_bot : LinearMap.ker φ = ⊥ :=
    congrArg Subrepresentation.toSubmodule <|
      ((inferInstance : IsSimpleOrder (Subrepresentation ρ)).eq_bot_or_eq_top W).resolve_right
        hW_ne_top
  obtain ⟨g, hg⟩ := hnt
  refine hg (LinearMap.ext fun u ↦ ?_)
  have hmem : ρ g u - u ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, map_sub,
      TauCeti.Representation.apply_of_mem_invariants_dual hφ g u, sub_self]
  rw [hker_bot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact hmem

/-- For any nontrivial irreducible $K$-linear representation $\rho$ of $G$,
$\mathrm{codim}_K(U^G) = \dim_K U$. -/
theorem groupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial
    (ρ : Representation K G U) [Representation.IsIrreducible ρ]
    (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    ρ.groupFixedCodim = Module.finrank K U := by
  rw [groupFixedCodim_def, invariants_eq_bot_of_isIrreducible_of_nontrivial ρ hnt,
    finrank_bot, Nat.sub_zero]

/-- For any nontrivial irreducible $K$-linear representation $\rho$ of $G$,
$\mathrm{codim}_K((U^*)^G) = \dim_K U$. -/
theorem dualGroupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial
    (ρ : Representation K G U) [Representation.IsIrreducible ρ]
    (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    ρ.dualGroupFixedCodim = Module.finrank K U := by
  rw [dualGroupFixedCodim_def, groupFixedCodim_def,
    dual_invariants_eq_bot_of_isIrreducible_of_nontrivial ρ hnt,
    finrank_bot, Subspace.dual_finrank_eq, Nat.sub_zero]

/-- **Scott's fixed-space inequality for nontrivial irreducible modules**: over any field $K$ and
group $G$, if $U$ is a finite-dimensional nontrivial irreducible $K[G]$-module and
$g_0, \dots, g_{r-1} \in G$ satisfy $g_0 \cdots g_{r-1} = 1$ and generate $G$, then
$$2 \dim_K U \le \sum_{i=0}^{r-1} \mathrm{codim}_K(U^{g_i}).$$ -/
theorem scott_fixedCodim_sum_ge_two_mul_finrank [Module.Finite K U]
    (ρ : Representation K G U) [Representation.IsIrreducible ρ]
    (hnt : ∃ x : G, ρ x ≠ LinearMap.id) {r : ℕ} (g : Fin r → G)
    (hprod : (List.ofFn g).prod = 1) (hgen : Subgroup.closure (Set.range g) = ⊤) :
    2 * Module.finrank K U ≤ ∑ i : Fin r, ρ.fixedCodim (g i) := by
  have h := ρ.scott_fixedCodim_sum_ge g hprod hgen
  rw [groupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial ρ hnt,
    dualGroupFixedCodim_eq_finrank_of_isIrreducible_of_nontrivial ρ hnt, ← two_mul] at h
  exact h

end NontrivialIrreducibleScott

section ScottSharpnessCounterexamples

private def permTwoSwapPair : Fin 2 → Equiv.Perm (Fin 2) :=
  fun _ ↦ Equiv.swap 0 1

private lemma prod_permTwoSwapPair : (List.ofFn permTwoSwapPair).prod = 1 := by decide

private lemma closure_permTwoSwapPair :
    Subgroup.closure (Set.range permTwoSwapPair) = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro σ
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ
    decide
  rcases hcases with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨0, rfl⟩

/-- **Sharpness counterexample (dropping nontriviality)**: the $1$-dimensional trivial complex
representation of $\mathrm{Perm}(\mathrm{Fin}\,2)$ on $\mathbb{C}$ is irreducible (`IsIrreducible`),
and the pair $((0\;1), (0\;1))$ has product $1$ and generates $\mathrm{Perm}(\mathrm{Fin}\,2)$, yet
$\sum_{i=0}^1 \mathrm{codim}_{\mathbb{C}}(\mathbb{C}^{g_i}) = 0 < 2 =
2 \dim_{\mathbb{C}} \mathbb{C}$. -/
theorem scott_two_mul_finrank_counterexample_trivial :
    ∃ (G : Type) (_ : Group G) (g : Fin 2 → G),
      let ρ := Representation.trivial ℂ G ℂ
      Representation.IsIrreducible ρ ∧
      (List.ofFn g).prod = 1 ∧
      Subgroup.closure (Set.range g) = ⊤ ∧
      ∑ i : Fin 2, ρ.fixedCodim (g i) = 0 ∧
      2 * Module.finrank ℂ ℂ = 2 ∧
      ¬ (2 * Module.finrank ℂ ℂ ≤ ∑ i : Fin 2, ρ.fixedCodim (g i)) := by
  refine ⟨Equiv.Perm (Fin 2), inferInstance, permTwoSwapPair, ?_⟩
  let ρ := Representation.trivial ℂ (Equiv.Perm (Fin 2)) ℂ
  have hirr : Representation.IsIrreducible ρ :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ one_ne_zero (α := ℂ) <| by
        have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
        rw [← h] at h1
        exact (Submodule.mem_bot ℂ).mp h1⟩
      eq_bot_or_eq_top := fun W ↦ by
        rcases (inferInstance : IsSimpleOrder (Submodule ℂ ℂ)).eq_bot_or_eq_top W.toSubmodule with
          hb | ht
        · exact Or.inl (Subrepresentation.ext hb)
        · exact Or.inr (Subrepresentation.ext ht) }
  have hcod : ∀ x : Equiv.Perm (Fin 2), ρ.fixedCodim x = 0 := fun x ↦ by
    have htop : ρ.fixedSubspace x = ⊤ := by
      ext c
      simp [ρ, mem_fixedSubspace_iff]
    rw [fixedCodim_def, htop, finrank_top, Nat.sub_self]
  have hsum : ∑ i : Fin 2, ρ.fixedCodim (permTwoSwapPair i) = 0 := by
    simp [hcod]
  have hdim : 2 * Module.finrank ℂ ℂ = 2 := by
    rw [Module.finrank_self]
  refine ⟨hirr, prod_permTwoSwapPair, closure_permTwoSwapPair, hsum, hdim, ?_⟩
  change ¬ (2 * Module.finrank ℂ ℂ ≤ ∑ i : Fin 2, ρ.fixedCodim (permTwoSwapPair i))
  rw [hdim, hsum]
  decide

private noncomputable def permTwoComplexRep :
    Representation ℂ (Equiv.Perm (Fin 2)) (Fin 2 → ℂ) where
  toFun σ :=
    { toFun := fun v i ↦ v (σ⁻¹ i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; simp
  map_mul' σ τ := by ext v i; simp [_root_.mul_inv_rev, Equiv.Perm.mul_apply]

/-- **Sharpness counterexample (dropping irreducibility)**: the $2$-dimensional complex permutation
representation $\mathbf{1} \oplus \mathrm{sgn}$ of $\mathrm{Perm}(\mathrm{Fin}\,2)$ on
$\mathbb{C}^2$ is nontrivial ($\exists x,\, \rho(x) \neq \mathrm{id}$), and the pair
$((0\;1), (0\;1))$ has product $1$ and generates $\mathrm{Perm}(\mathrm{Fin}\,2)$, yet
$\sum_{i=0}^1 \mathrm{codim}_{\mathbb{C}}((\mathbb{C}^2)^{g_i}) = 1 + 1 = 2 < 4 =
2 \dim_{\mathbb{C}} \mathbb{C}^2$. -/
theorem scott_two_mul_finrank_counterexample_reducible :
    ∃ (G U : Type) (_ : Group G) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : Module.Finite ℂ U)
      (ρ : Representation ℂ G U) (g : Fin 2 → G),
      (∃ x : G, ρ x ≠ LinearMap.id) ∧
      ¬ Representation.IsIrreducible ρ ∧
      (List.ofFn g).prod = 1 ∧
      Subgroup.closure (Set.range g) = ⊤ ∧
      ∑ i : Fin 2, ρ.fixedCodim (g i) = 2 ∧
      2 * Module.finrank ℂ U = 4 ∧
      ¬ (2 * Module.finrank ℂ U ≤ ∑ i : Fin 2, ρ.fixedCodim (g i)) := by
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let g : Fin 2 → Equiv.Perm (Fin 2) := fun _ ↦ s
  refine ⟨Equiv.Perm (Fin 2), Fin 2 → ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, permTwoComplexRep, g, ?_⟩
  have hnt : ∃ x : Equiv.Perm (Fin 2), permTwoComplexRep x ≠ LinearMap.id := by
    refine ⟨s, fun h ↦ one_ne_zero (α := ℂ) ?_⟩
    have hv := congrFun (DFunLike.congr_fun h ![1, 0]) 0
    simpa [permTwoComplexRep, s] using hv.symm
  have hprod : (List.ofFn g).prod = 1 := by decide
  have hgen : Subgroup.closure (Set.range g) = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro σ
    have hcases : σ = 1 ∨ σ = s := by
      revert σ
      decide
    rcases hcases with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨0, rfl⟩
  let diagVec : Fin 2 → ℂ := fun _ ↦ 1
  have hdiag_mem : diagVec ∈ permTwoComplexRep.fixedSubspace s := by
    rw [mem_fixedSubspace_iff]
    ext i
    rfl
  have hdiag_ne : (⟨diagVec, hdiag_mem⟩ : permTwoComplexRep.fixedSubspace s) ≠ 0 := by
    intro h0
    have hc : diagVec 0 = 0 := congrFun (congrArg Subtype.val h0) 0
    exact one_ne_zero hc
  have hfix_dim : Module.finrank ℂ (permTwoComplexRep.fixedSubspace s) = 1 := by
    refine finrank_eq_one ⟨diagVec, hdiag_mem⟩ hdiag_ne fun w ↦ ⟨w.val 0, ?_⟩
    apply Subtype.ext
    ext i
    have hw := (mem_fixedSubspace_iff _ _ _).mp w.property
    have h01 : w.val 1 = w.val 0 := by
      have h1 := congrFun hw 1
      simpa [permTwoComplexRep, s] using h1.symm
    fin_cases i
    · simp [diagVec]
    · simp [diagVec, h01]
  have hcod_s : permTwoComplexRep.fixedCodim s = 1 := by
    rw [fixedCodim_def, Module.finrank_fin_fun, hfix_dim]
  have hsum : ∑ i : Fin 2, permTwoComplexRep.fixedCodim (g i) = 2 := by
    simp [g, hcod_s]
  have hdim : 2 * Module.finrank ℂ (Fin 2 → ℂ) = 4 := by
    rw [Module.finrank_fin_fun]
  have hnot_irr : ¬ Representation.IsIrreducible permTwoComplexRep := fun hirr ↦ by
    have hscott := scott_fixedCodim_sum_ge_two_mul_finrank (ρ := permTwoComplexRep) hnt g hprod hgen
    omega
  exact ⟨hnt, hnot_irr, hprod, hgen, hsum, hdim, by omega⟩

end ScottSharpnessCounterexamples

end Representation
