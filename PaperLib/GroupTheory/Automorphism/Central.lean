module
public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Automorphism.QuotientCenter
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.PGroup.Extraspecial
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.NoncommCoprod

/-! # Central Automorphisms, Stability Subgroups, Miller Groups, and Direct Products
Formalization of `MulAut.centralAutSubgroup`, Zassenhaus's `MulAut.stabilitySubgroup`, Miller groups
(`Group.IsMillerGroup`) with Hopkins', Miller's, and Earnley's theorems, the Curran–McCaughan
characterization (`centralAutSubgroup = innerAut`), Fitting's lemma for normal endomorphisms, the
Bidwell–Curran–McCaughan theorem, and concrete witnesses.

## Main declarations
`MulAut.centralAutSubgroup`, `MulAut.stabilitySubgroup`,
`MulAut.isMulCommutative_stabilitySubgroup`, `MulAut.exponent_stabilitySubgroup_dvd`,
`MulAut.isPGroup_stabilitySubgroup`, `Subgroup.IsDirectFactor`,
`Subgroup.prodMulEquivOfNormalDisjoint`, `Group.IsMillerGroup`,
`Group.IsMillerGroup.apply_eq_self_of_mem_commutator`,
`Group.IsMillerGroup.no_abelian_directFactor`, `Group.IsMillerGroup.not_isCyclic_center`,
`Group.IsMillerGroup.not_isCyclic_frattini`, `MulAut.centralAutSubgroup_eq_innerAut_iff`,
`Group.IsMillerGroup.exists_centralAutSubgroup_notMem_innerAut`,
`Group.HasNoCommonDirectFactor`, `MonoidHom.IsNormalEndo.fitting_decomposition`,
`MonoidHom.IsNormalEndo.ker_pow_card_add_eq`, `MulAut.prodFstAut`, `MulAut.prodSndAut`, and
witnesses on `DihedralGroup 4`, `Multiplicative (ZMod 2)`, and
`Multiplicative (ZMod 3) × Perm 3`.

## References

* Rahul Dattatraya Kitture, Manoj K. Yadav, *Note on Caranti's Method of Construction of Miller
  groups*, arXiv:1607.02247 (2016) (source licensed under CC0 1.0).
-/
public section
open scoped commutatorElement IsMulCommutative
universe u v
/-! ### 1. Central Automorphisms -/
namespace MulAut
section CentralAutSubgroup
/-- The central automorphism subgroup $\mathrm{Aut}_c(G) \le \mathrm{Aut}(G)$, consisting of all
automorphisms of `G` inducing the identity on `G ⧸ Subgroup.center G`. -/
def centralAutSubgroup (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (quotientCenter (G := G)).ker
/-- Definitional unfolding of `MulAut.centralAutSubgroup`. -/
theorem centralAutSubgroup_def (G : Type*) [Group G] :
    centralAutSubgroup G = (quotientCenter (G := G)).ker := by rfl
/-- `φ : MulAut G` is central iff `g⁻¹ * φ g ∈ Subgroup.center G` for all `g : G`. -/
@[simp, grind =] theorem mem_centralAutSubgroup_iff {G : Type*} [Group G] {φ : MulAut G} :
    φ ∈ centralAutSubgroup G ↔ ∀ g : G, g⁻¹ * φ g ∈ Subgroup.center G :=
  mem_ker_quotientCenter_iff φ
/-- `φ : MulAut G` is central iff it commutes with every inner conjugation `MulAut.conj g`. -/
theorem mem_centralAutSubgroup_iff_commute_conj {G : Type*} [Group G] {φ : MulAut G} :
    φ ∈ centralAutSubgroup G ↔ ∀ g : G, Commute φ (conj g) := by
  rw [mem_centralAutSubgroup_iff]; refine forall_congr' fun g ↦ ?_
  rw [← ker_conj_eq_center, MonoidHom.mem_ker, map_mul, map_inv, ← mul_conj_mul_inv φ g]
  refine ⟨fun h ↦ ?_, fun h ↦ by
    calc (conj g)⁻¹ * (φ * conj g * φ⁻¹) = (conj g)⁻¹ * (conj g * φ * φ⁻¹) := by rw [h.eq]
      _ = 1 := by group⟩
  rw [inv_mul_eq_one] at h; rw [commute_iff_eq]
  calc φ * conj g = (φ * conj g * φ⁻¹) * φ := by group
    _ = conj g * φ := by rw [← h]
/-- `MulAut.centralAutSubgroup G` is the centralizer of `MulAut.innerAut G` inside `MulAut G`. -/
theorem centralAutSubgroup_eq_centralizer_innerAut (G : Type*) [Group G] :
    centralAutSubgroup G = Subgroup.centralizer (innerAut G : Set (MulAut G)) := by
  ext φ; rw [mem_centralAutSubgroup_iff_commute_conj, Subgroup.mem_centralizer_iff]
  simp only [SetLike.mem_coe, mem_innerAut_iff]
  exact ⟨fun h ψ ⟨g, hg⟩ ↦ hg ▸ (h g).symm.eq, fun h g ↦ (h (conj g) ⟨g, rfl⟩).symm⟩
/-- For any commutative group `G`, `MulAut.centralAutSubgroup G = ⊤`. -/
theorem centralAutSubgroup_eq_top_of_isMulCommutative (G : Type*) [Group G] [IsMulCommutative G] :
    centralAutSubgroup G = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro φ; rw [mem_centralAutSubgroup_iff, Subgroup.center_eq_top]
  exact fun _ ↦ Subgroup.mem_top _
/-- `MulAut.innerAut G ≤ MulAut.centralAutSubgroup G` iff `commutator G ≤ Subgroup.center G`. -/
theorem innerAut_le_centralAutSubgroup_iff (G : Type*) [Group G] :
    innerAut G ≤ centralAutSubgroup G ↔ commutator G ≤ Subgroup.center G := by
  rw [_root_.commutator_def, Subgroup.commutator_le]; constructor
  · intro h x _ y _; simpa [conj_apply, commutatorElement_def, mul_assoc] using
      (mem_centralAutSubgroup_iff.mp (h ⟨y, rfl⟩)) x⁻¹
  · rintro h _ ⟨g, rfl⟩; rw [mem_centralAutSubgroup_iff]; intro x
    simpa [conj_apply, commutatorElement_def, mul_assoc] using
      h x⁻¹ (Subgroup.mem_top _) g (Subgroup.mem_top _)
/-- Every central automorphism fixes every simple commutator `⁅x, y⁆` pointwise. -/
theorem centralAutSubgroup_apply_commutatorElement {G : Type*} [Group G] {φ : MulAut G}
    (hφ : φ ∈ centralAutSubgroup G) (x y : G) : φ ⁅x, y⁆ = ⁅x, y⁆ := by
  rw [map_commutatorElement, (mul_inv_cancel_left x (φ x)).symm, (mul_inv_cancel_left y (φ y)).symm]
  exact TauCeti.commutatorElement_mul_mul_of_mem_center
    (mem_centralAutSubgroup_iff.mp hφ x) (mem_centralAutSubgroup_iff.mp hφ y)
/-- Every central automorphism fixes `commutator G` pointwise. -/
theorem centralAutSubgroup_eqOn_commutator {G : Type*} [Group G] {φ : MulAut G}
    (hφ : φ ∈ centralAutSubgroup G) {z : G} (hz : z ∈ commutator G) : φ z = z := by
  rw [commutator_eq_closure] at hz
  refine Subgroup.closure_induction (fun _ h ↦ let ⟨_, _, e⟩ := h; e ▸
      centralAutSubgroup_apply_commutatorElement hφ _ _)
    (map_one φ) (fun _ _ _ _ ha hb ↦ by rw [map_mul, ha, hb])
    (fun _ _ ha ↦ by rw [map_inv, ha]) hz
end CentralAutSubgroup
/-! ### 2. Zassenhaus Stability Subgroup -/
section StabilitySubgroup
variable {G : Type*} [Group G]
/-- Zassenhaus's stability subgroup for `N ≤ G`: automorphisms fixing `N` and `G ⧸ N`. -/
def stabilitySubgroup (N : Subgroup G) : Subgroup (MulAut G) where
  carrier := {φ : MulAut G | (∀ n ∈ N, φ n = n) ∧ ∀ g : G, g⁻¹ * φ g ∈ N}
  one_mem' := ⟨fun _ _ ↦ rfl, fun g ↦ by simp⟩
  mul_mem' {φ ψ} hφ hψ := ⟨fun n hn ↦ by simp [hψ.1 n hn, hφ.1 n hn], fun g ↦ by
    simpa [mul_assoc] using N.mul_mem (hψ.2 g) (hφ.2 (ψ g))⟩
  inv_mem' {φ} hφ := ⟨fun n hn ↦ φ.injective (by simp [hφ.1 n hn]), fun g ↦ by
    have h1 := hφ.2 (φ.symm g); rw [φ.apply_symm_apply] at h1; simpa using N.inv_mem h1⟩
/-- Definitional characterization of the carrier of `MulAut.stabilitySubgroup`. -/
theorem stabilitySubgroup_def (N : Subgroup G) : (stabilitySubgroup N : Set (MulAut G)) =
    {φ : MulAut G | (∀ n ∈ N, φ n = n) ∧ ∀ g : G, g⁻¹ * φ g ∈ N} := by rfl
/-- Membership characterization for `MulAut.stabilitySubgroup`. -/
@[simp, grind =] theorem mem_stabilitySubgroup_iff {N : Subgroup G} {φ : MulAut G} :
    φ ∈ stabilitySubgroup N ↔ (∀ n ∈ N, φ n = n) ∧ ∀ g : G, g⁻¹ * φ g ∈ N := Iff.rfl
/-- For `φ ∈ stabilitySubgroup N` and `g : G`, `g⁻¹ * φ g ∈ Subgroup.center N`. -/
theorem inv_mul_mem_center_of_mem_stabilitySubgroup {N : Subgroup G} [N.Normal]
    {φ : MulAut G} (hφ : φ ∈ stabilitySubgroup N) (g : G) :
    (⟨g⁻¹ * φ g, (mem_stabilitySubgroup_iff.mp hφ).2 g⟩ : N) ∈ Subgroup.center N := by
  rw [Subgroup.mem_center_iff]; rintro ⟨n, hn⟩; apply Subtype.ext
  have h1 := (mem_stabilitySubgroup_iff.mp hφ).1 _ (‹N.Normal›.conj_mem n hn g)
  have h2 : φ (g * n * g⁻¹) = φ g * n * (φ g)⁻¹ := by
    rw [map_mul, map_mul, map_inv, (mem_stabilitySubgroup_iff.mp hφ).1 n hn]
  calc n * (g⁻¹ * φ g) = g⁻¹ * (g * n * g⁻¹) * φ g := by group
    _ = g⁻¹ * (φ g * n * (φ g)⁻¹) * φ g := by rw [h2.symm.trans h1]
    _ = (g⁻¹ * φ g) * n := by group
/-- Unconditionally, `MulAut.stabilitySubgroup N` is commutative. -/
theorem isMulCommutative_stabilitySubgroup (N : Subgroup G) [N.Normal] :
    IsMulCommutative (stabilitySubgroup N) := by
  refine ⟨⟨fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ ↦ Subtype.ext (MulEquiv.ext fun g ↦ ?_)⟩⟩
  have hφ_fix := (mem_stabilitySubgroup_iff.mp hφ).1
  have hψ_fix := (mem_stabilitySubgroup_iff.mp hψ).1
  have hφ_mem := (mem_stabilitySubgroup_iff.mp hφ).2 g
  have hψ_mem := (mem_stabilitySubgroup_iff.mp hψ).2 g
  have hcomm : (g⁻¹ * φ g) * (g⁻¹ * ψ g) = (g⁻¹ * ψ g) * (g⁻¹ * φ g) :=
    (congrArg Subtype.val (Subgroup.mem_center_iff.mp
      (inv_mul_mem_center_of_mem_stabilitySubgroup hφ g) ⟨g⁻¹ * ψ g, hψ_mem⟩)).symm
  calc (φ * ψ) g = φ (g * (g⁻¹ * ψ g)) := by rw [mul_apply, mul_inv_cancel_left]
    _ = φ g * (g⁻¹ * ψ g) := by rw [map_mul, hφ_fix _ hψ_mem]
    _ = g * ((g⁻¹ * φ g) * (g⁻¹ * ψ g)) := by group
    _ = g * ((g⁻¹ * ψ g) * (g⁻¹ * φ g)) := by rw [hcomm]
    _ = ψ g * (g⁻¹ * φ g) := by group
    _ = (ψ * φ) g := by rw [mul_apply, ← hψ_fix _ hφ_mem, ← map_mul, mul_inv_cancel_left]
private theorem stabilitySubgroup_pow_apply {N : Subgroup G}
    {φ : MulAut G} (hφ : φ ∈ stabilitySubgroup N) (k : ℕ) (g : G) :
    (φ ^ k) g = g * (g⁻¹ * φ g) ^ k := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', mul_apply, ih, map_mul, map_pow,
      (mem_stabilitySubgroup_iff.mp hφ).1 _ ((mem_stabilitySubgroup_iff.mp hφ).2 g),
      pow_succ', ← mul_assoc, mul_inv_cancel_left]
/-- If `(z : center N) ^ k = 1` for all `z`, then `(φ : stabilitySubgroup N) ^ k = 1`. -/
theorem pow_eq_one_of_mem_stabilitySubgroup {N : Subgroup G} [N.Normal]
    {φ : MulAut G} (hφ : φ ∈ stabilitySubgroup N) {k : ℕ}
    (hk : ∀ z : Subgroup.center N, z ^ k = 1) : φ ^ k = 1 := by
  ext g; rw [stabilitySubgroup_pow_apply hφ k g, show (g⁻¹ * φ g) ^ k = 1 from
    congrArg (fun z : Subgroup.center N ↦ ((z : N) : G))
      (hk ⟨_, inv_mul_mem_center_of_mem_stabilitySubgroup hφ g⟩), mul_one, one_apply]
/-- The exponent of `MulAut.stabilitySubgroup N` divides `Monoid.exponent (Subgroup.center N)`. -/
theorem exponent_stabilitySubgroup_dvd (N : Subgroup G) [N.Normal] :
    Monoid.exponent (stabilitySubgroup N) ∣ Monoid.exponent (Subgroup.center N) := by
  rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; rintro ⟨φ, hφ⟩
  exact Subtype.ext (pow_eq_one_of_mem_stabilitySubgroup hφ fun z ↦ Monoid.pow_exponent_eq_one z)
/-- When `Subgroup.center N` is a finite `p`-group, `stabilitySubgroup N` is a `p`-group. -/
theorem isPGroup_stabilitySubgroup {p : ℕ} (N : Subgroup G) [N.Normal]
    [Finite (Subgroup.center N)] (hZ : IsPGroup p (Subgroup.center N)) :
    IsPGroup p (stabilitySubgroup N) :=
  let ⟨_, hk⟩ := hZ.exists_exponent_dvd_pow
  IsPGroup.of_exponent_dvd_pow ((exponent_stabilitySubgroup_dvd N).trans hk)
end StabilitySubgroup
end MulAut

/-! ### 3. Internal Direct Factors, Miller Groups, Hopkins' Theorem, and Earnley's Theorem -/
namespace Subgroup
section DirectFactor
variable {G : Type*} [Group G]
/-- A subgroup `H ≤ G` is an internal *direct factor* of `G` if there exists a complementary
subgroup `K ≤ G` such that both `H` and `K` are normal in `G`, `Disjoint H K`, and `H ⊔ K = ⊤`. -/
@[expose] def IsDirectFactor (H : Subgroup G) : Prop :=
  ∃ K : Subgroup G, H.Normal ∧ K.Normal ∧ Disjoint H K ∧ H ⊔ K = ⊤
/-- Definitional unfolding of `Subgroup.IsDirectFactor`. -/
theorem isDirectFactor_def (H : Subgroup G) :
    H.IsDirectFactor = (∃ K : Subgroup G, H.Normal ∧ K.Normal ∧ Disjoint H K ∧ H ⊔ K = ⊤) := rfl
/-- Characterization of `Subgroup.IsDirectFactor`. -/
@[simp, grind =] theorem isDirectFactor_iff {H : Subgroup G} :
    H.IsDirectFactor ↔ ∃ K : Subgroup G, H.Normal ∧ K.Normal ∧ Disjoint H K ∧ H ⊔ K = ⊤ := Iff.rfl
/-- Every internal direct factor of `G` is normal in `G`. -/
theorem IsDirectFactor.normal {H : Subgroup G} (hH : H.IsDirectFactor) : H.Normal :=
  hH.choose_spec.1
/-- Internal direct-product isomorphism `H × K ≃* G` from normal disjoint spanning subgroups. -/
noncomputable def prodMulEquivOfNormalDisjoint {H K : Subgroup G} [H.Normal] [K.Normal]
    (hdisj : Disjoint H K) (hsup : H ⊔ K = ⊤) : H × K ≃* G :=
  MulEquiv.ofBijective
    (H.subtype.noncommCoprod K.subtype fun h k ↦
      commute_of_normal_of_disjoint H K ‹_› ‹_› hdisj h k h.property k.property) <| by
    have hHK : H.IsComplement' K :=
      isComplement'_of_disjoint_and_mul_eq_univ hdisj (by rw [← mul_normal, hsup]; rfl)
    convert (isComplement_iff_bijective H K).mp hHK using 1
    ext ⟨h, k⟩
    exact MonoidHom.noncommCoprod_apply H.subtype K.subtype _ (h, k)
@[simp] theorem prodMulEquivOfNormalDisjoint_apply {H K : Subgroup G} [H.Normal] [K.Normal]
    (hdisj : Disjoint H K) (hsup : H ⊔ K = ⊤) (p : H × K) :
    prodMulEquivOfNormalDisjoint hdisj hsup p = p.1.val * p.2.val := by rfl
/-- If `H.IsDirectFactor`, then `G` decomposes internally as `G ≃* H × K`. -/
theorem IsDirectFactor.exists_mulEquiv_prod {H : Subgroup G} (hH : H.IsDirectFactor) :
    ∃ K : Subgroup G, H.Normal ∧ K.Normal ∧ Disjoint H K ∧ H ⊔ K = ⊤ ∧ Nonempty (G ≃* H × K) :=
  let ⟨K, hHn, hKn, hdisj, hsup⟩ := hH
  ⟨K, hHn, hKn, hdisj, hsup, ⟨(prodMulEquivOfNormalDisjoint hdisj hsup).symm⟩⟩
/-- Every external product decomposition `e : G ≃* A × B` yields complementary direct factors
isomorphic to `A` and `B`. -/
theorem isDirectFactor_comap_inl_and_inr {A B : Type*} [Group A] [Group B] (e : G ≃* A × B) :
    ((MonoidHom.inl A B).range.comap e.toMonoidHom).IsDirectFactor ∧
      ((MonoidHom.inr A B).range.comap e.toMonoidHom).IsDirectFactor ∧
      Nonempty (((MonoidHom.inl A B).range.comap e.toMonoidHom) ≃* A) ∧
      Nonempty (((MonoidHom.inr A B).range.comap e.toMonoidHom) ≃* B) := by
  let H := (MonoidHom.inl A B).range.comap e.toMonoidHom
  let K := (MonoidHom.inr A B).range.comap e.toMonoidHom
  have hHin : (MonoidHom.inl A B).range = (MonoidHom.snd A B).ker := by
    ext ⟨a, b⟩; exact ⟨fun ⟨_, hx⟩ ↦ (congrArg Prod.snd hx).symm,
      fun h ↦ ⟨a, Prod.ext rfl (MonoidHom.mem_ker.mp h).symm⟩⟩
  have hKin : (MonoidHom.inr A B).range = (MonoidHom.fst A B).ker := by
    ext ⟨a, b⟩; exact ⟨fun ⟨_, hx⟩ ↦ (congrArg Prod.fst hx).symm,
      fun h ↦ ⟨b, Prod.ext (MonoidHom.mem_ker.mp h).symm rfl⟩⟩
  have hHn : H.Normal := by
    change ((MonoidHom.inl A B).range.comap e.toMonoidHom).Normal; rw [hHin]; infer_instance
  have hKn : K.Normal := by
    change ((MonoidHom.inr A B).range.comap e.toMonoidHom).Normal; rw [hKin]; infer_instance
  have hdisj : Disjoint H K := disjoint_iff_inf_le.mpr fun _ ⟨⟨_, ha⟩, ⟨_, hb⟩⟩ ↦ mem_bot.mpr <|
    e.injective (Prod.ext (by simpa using congrArg Prod.fst hb.symm)
      (by simpa using congrArg Prod.snd ha.symm) |>.trans (map_one e).symm)
  have hsup : H ⊔ K = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [show x = e.symm (MonoidHom.inl A B (e x).1) * e.symm (MonoidHom.inr A B (e x).2) from by
      rw [← map_mul]; apply e.injective; rw [e.apply_symm_apply]; ext <;> simp]
    exact mul_mem_sup ⟨(e x).1, (e.apply_symm_apply _).symm⟩ ⟨(e x).2, (e.apply_symm_apply _).symm⟩
  let eA : H ≃* A :=
    { toFun := fun x ↦ (e x.val).1, invFun := fun a ↦ ⟨e.symm (a, 1), ⟨a, by simp⟩⟩
      left_inv := fun ⟨x, ⟨a, ha⟩⟩ ↦ Subtype.ext <| e.injective <| by
        have : e x = (a, 1) := ha.symm; simp [this]
      right_inv := fun _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
  let eB : K ≃* B :=
    { toFun := fun x ↦ (e x.val).2, invFun := fun b ↦ ⟨e.symm (1, b), ⟨b, by simp⟩⟩
      left_inv := fun ⟨x, ⟨b, hb⟩⟩ ↦ Subtype.ext <| e.injective <| by
        have : e x = (1, b) := hb.symm; simp [this]
      right_inv := fun _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
  exact ⟨⟨K, hHn, hKn, hdisj, hsup⟩, ⟨H, hKn, hHn, hdisj.symm, sup_comm K H ▸ hsup⟩, ⟨eA⟩, ⟨eB⟩⟩
end DirectFactor
/-- The trivial subgroup `⊥` is a direct factor of `G`. -/
theorem isDirectFactor_bot (G : Type*) [Group G] : (⊥ : Subgroup G).IsDirectFactor :=
  ⟨⊤, inferInstance, inferInstance, disjoint_bot_left, bot_sup_eq ⊤⟩
/-- The whole group `⊤` is a direct factor of `G`. -/
theorem isDirectFactor_top (G : Type*) [Group G] : (⊤ : Subgroup G).IsDirectFactor :=
  ⟨⊥, inferInstance, inferInstance, disjoint_bot_right, sup_bot_eq ⊤⟩
end Subgroup
section FiniteAbelianPGroupAux
private def zmodPowerHom {C : Type*} [Group C] (m : ℕ) (c : C) (hc : c ^ m = 1) :
    Multiplicative (ZMod m) →* C := (ZMod.lift m ⟨zmultiplesHom (Additive C)
  (Additive.ofMul c), by simpa using congrArg Additive.ofMul hc⟩).toMultiplicativeLeft
private lemma zmodPowerHom_ofAdd_one {C : Type*} [Group C] (m : ℕ) (c : C) (hc : c ^ m = 1) :
    zmodPowerHom m c hc (Multiplicative.ofAdd 1) = c := by
  simpa [zmodPowerHom] using congrArg Additive.toMul (ZMod.lift_coe m
    ⟨zmultiplesHom (Additive C) (Additive.ofMul c), by simpa using congrArg Additive.ofMul hc⟩ 1)
private lemma zmodPowerHom_injective {C : Type*} [Group C] {m : ℕ} [NeZero m] {c : C}
    (hord : orderOf c = m) :
    Function.Injective (zmodPowerHom m c (hord ▸ pow_orderOf_eq_one c)) := by
  rw [injective_iff_map_eq_one]; intro x hx
  have h1 : x = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd x).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [h1, map_pow, zmodPowerHom_ofAdd_one] at hx
  have hdvd := orderOf_dvd_of_pow_eq_one hx; rw [hord] at hdvd
  have hzero : ((Multiplicative.toAdd x).val : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [ZMod.natCast_zmod_val] at hzero; rw [← ofAdd_toAdd x, hzero, ofAdd_zero]
private lemma isPGroup_multiplicative_zmod_of_dvd {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsPGroup p G) (e : Multiplicative (ZMod n) →* G) (he : Function.Injective e) :
    ∃ a : ℕ, n = p ^ a := by
  have hP := hG.of_injective e he
  have hcard : Nat.card (Multiplicative (ZMod n)) = n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  by_cases hn0 : n = 0
  · subst hn0; obtain ⟨k, hk⟩ := hP (Multiplicative.ofAdd 1); rw [← ofAdd_nsmul, nsmul_one] at hk
    exact absurd (by simpa using Multiplicative.ofAdd.injective hk : p ^ k = 0)
      (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  · have : NeZero n := ⟨hn0⟩; obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hP
    exact ⟨a, hcard.symm.trans ha⟩
private lemma isPGroup_zmod_prod_factors {p : ℕ} [Fact p.Prime] {A : Type*} [CommGroup A]
    (hA : IsPGroup p A) {ι : Type*} {n : ι → ℕ} (hn1 : ∀ i, 1 < n i)
    (e : A ≃* ∀ i : ι, Multiplicative (ZMod (n i))) : ∀ i : ι, ∃ a : ℕ, 1 ≤ a ∧ n i = p ^ a := by
  classical
  intro i; obtain ⟨a, ha_eq⟩ := isPGroup_multiplicative_zmod_of_dvd hA
    (e.symm.toMonoidHom.comp (MonoidHom.mulSingle (fun j ↦ Multiplicative (ZMod (n j))) i))
    (e.symm.injective.comp fun _ _ hab ↦ by simpa using congrFun hab i)
  refine ⟨a, ?_, ha_eq⟩; by_contra ha0; have ha' : a = 0 := by omega
  have hlt := hn1 i; rw [ha_eq, ha', pow_zero] at hlt; omega
private lemma isCyclic_of_natCard_top_ohm_one_le {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommGroup A] [Finite A] (hA : IsPGroup p A)
    (hle : Nat.card ↥((⊤ : Subgroup A).ohm p 1) ≤ p) : IsCyclic A := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨ι, _, n, hn1, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite A
  choose a ha1 ha_eq using isPGroup_zmod_prod_factors hA hn1 e
  have hle_iota : Fintype.card ι ≤ 1 := by
    have : ∀ i, NeZero (n i) := fun i ↦ ⟨by have := hn1 i; omega⟩
    let x (i : ι) : Multiplicative (ZMod (n i)) :=
      Multiplicative.ofAdd ((p ^ (a i - 1) : ℕ) : ZMod (n i))
    have hx_pow (i : ι) : (x i) ^ p = 1 := by
      dsimp only [x]; rw [← ofAdd_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
        Nat.sub_add_cancel (ha1 i), ← ha_eq i, ZMod.natCast_self, ofAdd_zero]
    have hx_ne (i : ι) : x i ≠ 1 := fun h1 ↦ by
      have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (a i - 1)) (n i)).mp
        (Multiplicative.ofAdd.injective h1)
      rw [ha_eq i] at hdvd; have := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
      have := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt (ha1 i) Nat.one_pos); omega
    let g : (ι → Fin p) → ↥((⊤ : Subgroup A).ohm p 1) := fun c ↦
      ⟨e.symm (fun i ↦ (x i) ^ (c i).val), Subgroup.mem_top_ohm_iff_pow_eq_one.mpr <| by
        rw [pow_one, ← map_pow, show (fun i ↦ (x i) ^ (c i).val) ^ p = 1 from
          funext fun i ↦ by rw [Pi.pow_apply, pow_right_comm, hx_pow i, one_pow]; rfl, map_one]⟩
    have hg_inj : Function.Injective g := fun c₁ c₂ hc ↦ funext fun i ↦ by
      have hmod := pow_eq_pow_iff_modEq.mp (congrFun (e.symm.injective (congrArg Subtype.val hc)) i)
      rw [Nat.ModEq, orderOf_eq_prime (hx_pow i) (hx_ne i), Nat.mod_eq_of_lt (c₁ i).isLt,
        Nat.mod_eq_of_lt (c₂ i).isLt] at hmod; exact Fin.ext hmod
    by_contra hgt; have hlt := Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < Fintype.card ι)
    have hcard_le : p ^ Fintype.card ι ≤ p := by simpa [Nat.card_fun, Nat.card_eq_fintype_card]
      using (Nat.card_le_card_of_injective g hg_inj).trans hle
    rw [pow_one] at hlt; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle_iota with h0 | h1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have : Subsingleton A := e.toEquiv.subsingleton; infer_instance
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1; have : Unique ι := ⟨⟨i₀⟩, hi₀⟩
    exact (e.trans (MulEquiv.piUnique fun i ↦ Multiplicative (ZMod (n i)))).symm.isCyclic.mp
      inferInstance
private lemma comm_mem_center {G : Type*} [Group G] (hc : commutator G ≤ Subgroup.center G)
    (x y : G) : ⁅x, y⁆ ∈ Subgroup.center G :=
  hc (_root_.commutator_def G ▸
    Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
end FiniteAbelianPGroupAux
namespace Group
section MillerGroup
/-- A group `G` is a *Miller group* if `¬ IsMulCommutative G` and `IsMulCommutative (MulAut G)`. -/
@[expose] def IsMillerGroup (G : Type*) [Group G] : Prop :=
  ¬ IsMulCommutative G ∧ IsMulCommutative (MulAut G)
/-- Definitional unfolding of `Group.IsMillerGroup`. -/
theorem isMillerGroup_def (G : Type*) [Group G] :
    IsMillerGroup G = (¬ IsMulCommutative G ∧ IsMulCommutative (MulAut G)) := rfl
/-- Characterization of `Group.IsMillerGroup`. -/
@[simp, grind =] theorem isMillerGroup_iff (G : Type*) [Group G] :
    IsMillerGroup G ↔ ¬ IsMulCommutative G ∧ IsMulCommutative (MulAut G) := Iff.rfl
/-- Noncommutativity extracted from `Group.IsMillerGroup`. -/
theorem IsMillerGroup.not_isMulCommutative {G : Type*} [Group G] (hG : IsMillerGroup G) :
    ¬ IsMulCommutative G := hG.1
/-- Commutativity of `MulAut G` extracted from `Group.IsMillerGroup`. -/
theorem IsMillerGroup.isMulCommutative_mulAut {G : Type*} [Group G] (hG : IsMillerGroup G) :
    IsMulCommutative (MulAut G) := hG.2
/-- Transport of `Group.IsMillerGroup` along a group isomorphism `e : G ≃* H`. -/
theorem IsMillerGroup.of_mulEquiv {G H : Type*} [Group G] [Group H] (hG : IsMillerGroup G)
    (e : G ≃* H) : IsMillerGroup H := by
  refine ⟨fun hH ↦ hG.1 ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩, ?_⟩
  have := hG.2
  exact ⟨⟨fun φ ψ ↦ (MulAut.congr e).symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
/-- Invariance of `Group.IsMillerGroup` under group isomorphisms. -/
theorem isMillerGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMillerGroup G ↔ IsMillerGroup H := ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩
/-- Every automorphism of a Miller group is central (`MulAut.centralAutSubgroup G = ⊤`). -/
theorem IsMillerGroup.centralAutSubgroup_eq_top {G : Type*} [Group G] (hG : IsMillerGroup G) :
    MulAut.centralAutSubgroup G = ⊤ := by
  have := hG.2; rw [Subgroup.eq_top_iff']; intro φ
  rw [MulAut.mem_centralAutSubgroup_iff_commute_conj]
  exact fun g ↦ mul_comm' φ (MulAut.conj g)
/-- In a Miller group, `commutator G ≤ Subgroup.center G`. -/
theorem IsMillerGroup.commutator_le_center {G : Type*} [Group G] (hG : IsMillerGroup G) :
    commutator G ≤ Subgroup.center G := by
  rw [← MulAut.innerAut_le_centralAutSubgroup_iff, hG.centralAutSubgroup_eq_top]; exact le_top
/-- **Hopkins' theorem (1929)**: every automorphism of a Miller group fixes `commutator G`. -/
theorem IsMillerGroup.apply_eq_self_of_mem_commutator {G : Type*} [Group G] (hG : IsMillerGroup G)
    (φ : MulAut G) {z : G} (hz : z ∈ commutator G) : φ z = z :=
  MulAut.centralAutSubgroup_eqOn_commutator (hG.centralAutSubgroup_eq_top ▸ Subgroup.mem_top φ) hz
private lemma exists_hom_ne_one_of_isPGroup {p : ℕ} [Fact p.Prime] {A B : Type*}
    [Group A] [Group B] [Finite A] [Finite B] [Nontrivial A] [Nontrivial B]
    (hA : IsPGroup p A) (hB : IsPGroup p B) : ∃ f : B →* A, f ≠ 1 := by
  classical
  have : IsNilpotent B := hB.isNilpotent
  obtain ⟨M, hM, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup B)).resolve_left bot_ne_top
  obtain ⟨hMnorm, hMidx⟩ := hB.normal_and_index_eq_prime_of_isCoatom hM
  let eQ : (B ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq
    (M.index_eq_card.symm.trans hMidx) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  obtain ⟨a₀, ha₀⟩ := exists_prime_orderOf_dvd_card' p
    (hA.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
  let f : B →* A := (zmodPowerHom p a₀ (ha₀ ▸ pow_orderOf_eq_one a₀)).comp
    (eQ.toMonoidHom.comp (QuotientGroup.mk' M))
  refine ⟨f, fun hf1 ↦ (orderOf_eq_prime_iff.mp ha₀).2 ?_⟩
  obtain ⟨b, hb⟩ := (eQ.surjective.comp (QuotientGroup.mk'_surjective M)) (Multiplicative.ofAdd 1)
  have hfb : f b = a₀ := by
    change zmodPowerHom p a₀ (ha₀ ▸ pow_orderOf_eq_one a₀)
      ((eQ.toMonoidHom.comp (QuotientGroup.mk' M)) b) = a₀
    rw [show (eQ.toMonoidHom.comp (QuotientGroup.mk' M)) b = Multiplicative.ofAdd 1 from hb,
      zmodPowerHom_ofAdd_one]
  rw [← hfb, hf1, MonoidHom.one_apply]
/-- Product-equivalence form of Miller's theorem: `G ≃* A × B` with `IsMulCommutative A`
forces `Subsingleton A` for finite odd-prime Miller `p`-groups. -/
theorem IsMillerGroup.no_abelian_directFactor_of_mulEquiv {G A B : Type*} [Group G] [Group A]
    [Group B] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G)
    (hG : IsMillerGroup G) [IsMulCommutative A] (e : G ≃* A × B) : Subsingleton A := by
  by_contra hntA; rw [not_subsingleton_iff_nontrivial] at hntA
  have hp : p.Prime := Fact.out; have hAB := hG.of_mulEquiv e
  have hPA := hP.of_surjective ((MonoidHom.fst A B).comp e.toMonoidHom)
    (Prod.fst_surjective.comp e.surjective)
  have hPB := hP.of_surjective ((MonoidHom.snd A B).comp e.toMonoidHom)
    (Prod.snd_surjective.comp e.surjective)
  have : Finite A := Finite.of_surjective ((MonoidHom.fst A B).comp e.toMonoidHom)
    (Prod.fst_surjective.comp e.surjective)
  have : Finite B := Finite.of_surjective ((MonoidHom.snd A B).comp e.toMonoidHom)
    (Prod.snd_surjective.comp e.surjective)
  have hnotB : ¬ IsMulCommutative B := fun _ ↦ hAB.not_isMulCommutative inferInstance
  have : Nontrivial B := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; exact hnotB inferInstance
  obtain ⟨f, hf1⟩ := exists_hom_ne_one_of_isPGroup hPA hPB
  let σ : MulAut (A × B) := ⟨⟨fun p ↦ (p.1⁻¹, p.2), fun p ↦ (p.1⁻¹, p.2),
    fun ⟨a, _⟩ ↦ Prod.ext (inv_inv a) rfl, fun ⟨a, _⟩ ↦ Prod.ext (inv_inv a) rfl⟩,
    fun _ _ ↦ Prod.ext (by simp [mul_comm']) rfl⟩
  let τ : MulAut (A × B) := ⟨⟨fun p ↦ (p.1 * f p.2, p.2), fun p ↦ (p.1 * (f p.2)⁻¹, p.2),
    fun _ ↦ Prod.ext (by simp [mul_assoc]) rfl, fun _ ↦ Prod.ext (by simp [mul_assoc]) rfl⟩,
    fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ Prod.ext (by
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
      rw [mul_assoc a₁ a₂, ← mul_assoc a₂ (f b₁), mul_comm' a₂ (f b₁), mul_assoc, mul_assoc]) rfl⟩
  have hcomm : σ * τ = τ * σ := have := hAB.isMulCommutative_mulAut; mul_comm' σ τ
  have hsq (b : B) : f b ^ 2 = 1 := by
    have hb := congrArg Prod.fst (DFunLike.congr_fun hcomm (1, b))
    change (1 * f b)⁻¹ = 1⁻¹ * f b at hb; rw [one_mul, inv_one, one_mul] at hb
    rw [sq]; conv_rhs => rw [← mul_inv_cancel (f b), hb]; exact mul_comm' _ _
  apply hf1; ext b; obtain ⟨k, hk⟩ := hPA (f b)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes ((hp.coprime_iff_not_dvd.mpr fun hd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)).pow_left k)
    (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one (hsq b)))
/-- **Miller's direct-factor theorem (internal-subgroup form)**: a finite odd-prime Miller
`p`-group admits no nontrivial abelian direct factor. -/
theorem IsMillerGroup.no_abelian_directFactor {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) (hG : IsMillerGroup G)
    {H : Subgroup G} (hH : H.IsDirectFactor) (hcomm : IsMulCommutative H) : H = ⊥ := by
  obtain ⟨K, -, -, -, -, ⟨e⟩⟩ := hH.exists_mulEquiv_prod
  have : Subsingleton H := hG.no_abelian_directFactor_of_mulEquiv hp2 hP e
  exact Subgroup.eq_bot_of_subsingleton H

/-! #### Baer's class-2 odd-prime addition and Earnley's theorem -/
private structure BaerAdd (G : Type*) where val : G
private def baerAddEquiv (G : Type*) : BaerAdd G ≃ G :=
  ⟨BaerAdd.val, BaerAdd.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[instance_reducible] private def instAddCommGroupBaerAdd {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) {h : ℕ} (hh : ∀ x : G, (x ^ 2) ^ h = x) :
    AddCommGroup (BaerAdd G) where
  add x y := ⟨x.val * y.val * (⁅x.val, y.val⁆ ^ h)⁻¹⟩
  zero := ⟨1⟩; neg x := ⟨x.val⁻¹⟩; nsmul n x := ⟨x.val ^ n⟩; zsmul n x := ⟨x.val ^ n⟩
  add_zero x := by apply congrArg BaerAdd.mk; change x.val * 1 * (⁅x.val, 1⁆ ^ h)⁻¹ = x.val; simp
  zero_add x := by apply congrArg BaerAdd.mk; change 1 * x.val * (⁅1, x.val⁆ ^ h)⁻¹ = x.val; simp
  neg_add_cancel x := by apply congrArg BaerAdd.mk; rw [(Commute.inv_left
    (Commute.refl x.val)).commutator_eq, one_pow, inv_one, mul_one, inv_mul_cancel]
  add_comm x y := by
    apply congrArg BaerAdd.mk; have hcxy := comm_mem_center hc x.val y.val
    have hsq : ⁅x.val, y.val⁆ = ⁅x.val, y.val⁆ ^ h * ⁅x.val, y.val⁆ ^ h := by
      have h2 := (hh ⁅x.val, y.val⁆).symm; rwa [← pow_mul, mul_comm 2 h, pow_mul, sq] at h2
    have hhalf : ⁅x.val, y.val⁆ * (⁅x.val, y.val⁆ ^ h)⁻¹ = (⁅y.val, x.val⁆ ^ h)⁻¹ := by
      rw [← commutatorElement_inv x.val y.val, inv_pow, inv_inv]
      conv_lhs => lhs; rw [hsq]
      rw [mul_assoc, mul_inv_cancel, mul_one]
    rw [show x.val * y.val = ⁅x.val, y.val⁆ * (y.val * x.val) by rw [commutatorElement_def]; group,
      ← Subgroup.mem_center_iff.mp hcxy (y.val * x.val), mul_assoc, hhalf]
  add_assoc x y z := by
    apply congrArg BaerAdd.mk; let c (u v : G) : G := (⁅u, v⁆ ^ h)⁻¹
    have hpow_c (p q : G) (hp : p ∈ Subgroup.center G) (hq : q ∈ Subgroup.center G) :
        ((p * q) ^ h)⁻¹ = (p ^ h)⁻¹ * (q ^ h)⁻¹ := by
      rw [(Commute.symm (Subgroup.mem_center_iff.mp hp q)).mul_pow, mul_inv_rev,
        ← Subgroup.mem_center_iff.mp (inv_mem (pow_mem hq h)) (p ^ h)⁻¹]
    have hcl (a b w v : G) (hw : w ∈ Subgroup.center G) : c (a * b * w) v = c a v * c b v := by
      dsimp only [c]; rw [commutatorElement_mul_left_of_commutator_le_center hc (a * b) w v,
        (Commute.symm (Subgroup.mem_center_iff.mp hw v)).commutator_eq, mul_one,
        commutatorElement_mul_left_of_commutator_le_center hc a b v]
      exact hpow_c _ _ (comm_mem_center hc a v) (comm_mem_center hc b v)
    have hcr (u a b w : G) (hw : w ∈ Subgroup.center G) : c u (a * b * w) = c u a * c u b := by
      dsimp only [c]; rw [commutatorElement_mul_right_of_commutator_le_center hc u (a * b) w,
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hw u), mul_one,
        commutatorElement_mul_right_of_commutator_le_center hc u a b]
      exact hpow_c _ _ (comm_mem_center hc u a) (comm_mem_center hc u b)
    have hcmem (u v : G) : c u v ∈ Subgroup.center G := inv_mem (pow_mem (comm_mem_center hc u v) h)
    change x.val * y.val * c x.val y.val * z.val * c (x.val * y.val * c x.val y.val) z.val =
      x.val * (y.val * z.val * c y.val z.val) * c x.val (y.val * z.val * c y.val z.val)
    have hz1 := (Subgroup.mem_center_iff.mp (hcmem x.val y.val) z.val).symm
    have hz2 := (Subgroup.mem_center_iff.mp (hcmem y.val z.val)
      (c x.val y.val * c x.val z.val)).symm
    rw [hcl _ _ _ _ (hcmem x.val y.val), hcr _ _ _ _ (hcmem y.val z.val),
      mul_assoc (x.val * y.val) _ z.val, hz1, ← mul_assoc (x.val * y.val) z.val,
      mul_assoc (x.val * y.val * z.val) (c x.val y.val) (c x.val z.val * c y.val z.val),
      ← mul_assoc (c x.val y.val) (c x.val z.val) (c y.val z.val), ← hz2]
    simp only [mul_assoc]
  nsmul_zero x := congrArg BaerAdd.mk (pow_zero x.val)
  nsmul_succ n x := congrArg BaerAdd.mk (by
    change x.val ^ (n + 1) = x.val ^ n * x.val * (⁅x.val ^ n, x.val⁆ ^ h)⁻¹
    rw [(Commute.pow_self x.val n).commutator_eq, one_pow, inv_one, mul_one, pow_succ])
  zsmul_zero' x := congrArg BaerAdd.mk (zpow_zero x.val)
  zsmul_succ' n x := congrArg BaerAdd.mk (by
    change x.val ^ ((n.succ : ℕ) : ℤ) =
      x.val ^ (n : ℤ) * x.val * (⁅x.val ^ (n : ℤ), x.val⁆ ^ h)⁻¹
    rw [(Commute.zpow_self x.val n).commutator_eq, one_pow, inv_one, mul_one, Nat.cast_succ,
      zpow_add_one])
  zsmul_neg' n x := congrArg BaerAdd.mk (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n + 1 : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])
private lemma exists_baer_half_of_odd_isPGroup {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] [Finite G] (hP : IsPGroup p G) : ∃ h : ℕ, ∀ x : G, (x ^ 2) ^ h = x := by
  obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp hP
  have hodd : p ^ k % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
  refine ⟨(p ^ k + 1) / 2, fun x ↦ ?_⟩
  rw [← pow_mul, show 2 * ((p ^ k + 1) / 2) = p ^ k + 1 by omega, pow_succ, hk x, one_mul]
/-- **Earnley's theorem (center)**: `Subgroup.center G` of a finite odd-prime Miller `p`-group is
not cyclic. -/
theorem IsMillerGroup.not_isCyclic_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) (hG : IsMillerGroup G) :
    ¬ IsCyclic (Subgroup.center G) := by
  classical
  intro _; have hp : p.Prime := Fact.out; have hc := hG.commutator_le_center
  obtain ⟨h, hh⟩ := exists_baer_half_of_odd_isPGroup hp2 hP
  let _ : AddCommGroup (BaerAdd G) := instAddCommGroupBaerAdd hc hh
  have : Finite (BaerAdd G) := Finite.of_equiv G (baerAddEquiv G).symm
  by_cases hohm : ∀ w : G, w ^ p = 1 → w ∈ Subgroup.center G
  · let A := Multiplicative (BaerAdd G)
    have hPA : IsPGroup p A := fun x ↦ let ⟨k, hk⟩ := hP (Multiplicative.toAdd x).val
      ⟨k, Multiplicative.toAdd.injective (congrArg BaerAdd.mk hk)⟩
    have hx_pow (x : ↥((⊤ : Subgroup A).ohm p 1)) : (Multiplicative.toAdd x.val).val ^ p = 1 := by
      have hx1 := Subgroup.mem_top_ohm_iff_pow_eq_one.mp x.property; rw [pow_one] at hx1
      exact congrArg BaerAdd.val (congrArg Multiplicative.toAdd hx1)
    let ι : ↥((⊤ : Subgroup A).ohm p 1) →
        ↥(powMonoidHom p : Subgroup.center G →* Subgroup.center G).ker := fun x ↦
      ⟨⟨_, hohm _ (hx_pow x)⟩, (by
        rw [MonoidHom.mem_ker, powMonoidHom_apply]; exact Subtype.ext (hx_pow x))⟩
    have hι_inj : Function.Injective ι := fun _ _ hxy ↦ Subtype.ext (Multiplicative.toAdd.injective
      (congrArg BaerAdd.mk (congrArg (fun z : ↥(powMonoidHom p : Subgroup.center G →*
        Subgroup.center G).ker ↦ (z.val : G)) hxy)))
    have : IsCyclic A := isCyclic_of_natCard_top_ohm_one_le hPA ((Nat.card_le_card_of_injective ι
      hι_inj).trans (by rw [IsCyclic.card_powMonoidHom_ker]; exact Nat.gcd_le_right _ hp.pos))
    obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := A)
    have : IsCyclic G := ⟨⟨(Multiplicative.toAdd a).val, fun g ↦
      let ⟨m, hm⟩ := ha (Multiplicative.ofAdd ⟨g⟩)
      ⟨m, congrArg BaerAdd.val (congrArg Multiplicative.toAdd hm)⟩⟩⟩
    exact hG.not_isMulCommutative inferInstance
  · push Not at hohm; obtain ⟨w, hwp, hwZ⟩ := hohm
    let φw : G →* Subgroup.center G :=
      { toFun := fun g ↦ ⟨⁅w, g⁆, comm_mem_center hc w g⟩, map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦
          Subtype.ext (commutatorElement_mul_right_of_commutator_le_center hc w a b) }
    have hφw_ne : φw ≠ 1 := fun h1 ↦ hwZ <| Subgroup.mem_center_iff.mpr fun g ↦
      (commutatorElement_eq_one_iff_mul_comm.mp
        (congrArg (fun z : Subgroup.center G ↦ (z : G)) (DFunLike.congr_fun h1 g))).symm
    have : Nontrivial φw.range := (Subgroup.nontrivial_iff_ne_bot _).mpr fun hbot ↦
      hφw_ne <| MonoidHom.ext fun g ↦ Subgroup.mem_bot.mp (hbot ▸ MonoidHom.mem_range.mpr ⟨g, rfl⟩)
    have hcard_range : Nat.card φw.range = p := by
      have hdvd : Monoid.exponent φw.range ∣ p :=
        Monoid.exponent_dvd_of_forall_pow_eq_one fun ⟨_, g, rfl⟩ ↦ Subtype.ext <| Subtype.ext <| by
          change ⁅w, g⁆ ^ p = 1; rw [← commutatorElement_pow_left_of_commutator_le_center hc w g p,
            hwp, commutatorElement_one_left]
      rw [IsCyclic.exponent_eq_card] at hdvd
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left Finite.one_lt_card.ne'
    obtain ⟨z₁, hz₁⟩ := IsCyclic.exists_generator (α := φw.range)
    let eZ := zmodMulEquivOfGenerator hz₁ hcard_range
    let lam := eZ.symm.toMonoidHom.comp φw.rangeRestrict
    let lamVal (g : G) : ℕ := (Multiplicative.toAdd (lam g)).val
    have hcomm_eq (g : G) : ⁅w, g⁆ = (z₁ : G) ^ lamVal g := by
      have h1 : φw.rangeRestrict g = eZ (lam g) := (eZ.apply_symm_apply _).symm
      have h2 : lam g = Multiplicative.ofAdd (1 : ZMod p) ^ lamVal g := by
        rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
      conv_lhs => change ((φw.rangeRestrict g : φw.range) : G)
      rw [h1]; conv_lhs => rw [h2, map_pow, zmodMulEquivOfGenerator_apply_ofAdd_one]; simp
    have hlam_center : ∀ z ∈ Subgroup.center G, lam z = 1 := fun z hz ↦ by
      have hφ1 : φw z = 1 :=
        Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz w))
      change eZ.symm (φw.rangeRestrict z) = 1
      rw [show φw.rangeRestrict z = 1 from Subtype.ext hφ1, map_one]
    have hlam_comm (u v : G) : lam ⁅u, v⁆ = 1 := hlam_center _ (comm_mem_center hc u v)
    have hlam_w : lam w = 1 := by
      change eZ.symm (φw.rangeRestrict w) = 1
      rw [show φw.rangeRestrict w = 1 from Subtype.ext (Subtype.ext (commutatorElement_self w)),
        map_one]
    have hpow_lam (u v : G) : w ^ lamVal (u * v) = w ^ lamVal u * w ^ lamVal v := by
      have hm : lamVal (u * v) = (lamVal u + lamVal v) % p := by
        change (Multiplicative.toAdd (lam (u * v))).val = _; rw [map_mul, toAdd_mul, ZMod.val_add]
      rw [hm, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod (lamVal u + lamVal v) p, pow_add,
        pow_mul, hwp, one_pow, one_mul]
    have hhalf_inv (z : G) : (z ^ h)⁻¹ * (z ^ h)⁻¹ = z⁻¹ := by
      rw [← mul_inv_rev, ← sq, ← pow_mul, mul_comm h 2, pow_mul, hh z]
    have hcomm_xy (u v : G) : ⁅u, w ^ lamVal v⁆ = ⁅v, w ^ lamVal u⁆ := by
      rw [commutatorElement_pow_right_of_commutator_le_center hc,
        commutatorElement_pow_right_of_commutator_le_center hc, ← commutatorElement_inv w u,
        ← commutatorElement_inv w v, hcomm_eq u, hcomm_eq v, inv_pow, inv_pow, ← pow_mul,
        ← pow_mul, mul_comm (lamVal u) (lamVal v)]
    let τFun (x : G) : G := x * w ^ lamVal x * (⁅x, w ^ lamVal x⁆ ^ h)⁻¹
    have hlam_τ (x : G) : lam (τFun x) = lam x := by simp [τFun, hlam_w, hlam_comm]
    let τHom : G →* G :=
      { toFun := τFun, map_one' := by simp [τFun, show lamVal 1 = 0 by simp [lamVal]]
        map_mul' := fun x y ↦ by
          set a := w ^ lamVal x; set b := w ^ lamVal y
          have hc_pow (p q : G) (hpZ : p ∈ Subgroup.center G) (hqZ : q ∈ Subgroup.center G) :
              ((p * q) ^ h)⁻¹ = (p ^ h)⁻¹ * (q ^ h)⁻¹ := by
            rw [(Commute.symm (Subgroup.mem_center_iff.mp hpZ q)).mul_pow, mul_inv_rev,
              ← Subgroup.mem_center_iff.mp (inv_mem (pow_mem hqZ h)) (p ^ h)⁻¹]
          have hzx : (⁅x, a⁆ ^ h)⁻¹ ∈ Subgroup.center G :=
            inv_mem (pow_mem (comm_mem_center hc x a) h)
          have hay : ⁅a, y⁆ ∈ Subgroup.center G := comm_mem_center hc a y
          have hcomm_ay : a * y = y * a * ⁅a, y⁆ :=
            (by rw [commutatorElement_def]; group : a * y = ⁅a, y⁆ * (y * a)).trans
              (Subgroup.mem_center_iff.mp hay (y * a)).symm
          dsimp only [τFun]
          rw [hpow_lam x y, commutatorElement_mul_left_of_commutator_le_center hc,
            commutatorElement_mul_right_of_commutator_le_center hc,
            commutatorElement_mul_right_of_commutator_le_center hc,
            hc_pow _ _ ((Subgroup.center G).mul_mem (comm_mem_center hc x a)
              (comm_mem_center hc x b))
              ((Subgroup.center G).mul_mem (comm_mem_center hc y a) (comm_mem_center hc y b)),
            hc_pow _ _ (comm_mem_center hc x a) (comm_mem_center hc x b),
            hc_pow _ _ (comm_mem_center hc y a) (comm_mem_center hc y b)]
          set zx := (⁅x, a⁆ ^ h)⁻¹; set zy := (⁅y, b⁆ ^ h)⁻¹
          set mid := (⁅x, b⁆ ^ h)⁻¹ * (⁅y, a⁆ ^ h)⁻¹
          have hmid : mid = ⁅a, y⁆ := by
            dsimp only [mid]; rw [hcomm_xy x y, hhalf_inv, commutatorElement_inv]
          calc x * y * (a * b) * (zx * (⁅x, b⁆ ^ h)⁻¹ * ((⁅y, a⁆ ^ h)⁻¹ * zy))
              = x * y * a * b * (zx * (mid * zy)) := by dsimp only [mid]; simp only [mul_assoc]
            _ = x * y * a * b * (mid * (zx * zy)) := by
                  congr 1; rw [← mul_assoc zx, (Subgroup.mem_center_iff.mp hzx mid).symm, mul_assoc]
            _ = x * (y * a * ⁅a, y⁆) * b * (zx * zy) := by
                  rw [hmid]; simp only [mul_assoc, ← Subgroup.mem_center_iff.mp hay b]
            _ = x * a * y * b * (zx * zy) := by rw [← hcomm_ay]; simp only [mul_assoc]
            _ = (x * a * zx) * (y * b * zy) := by
                  rw [mul_assoc (x * a) y b, mul_assoc (x * a) (y * b), ← mul_assoc (y * b) zx zy,
                    Subgroup.mem_center_iff.mp hzx (y * b)]; simp only [mul_assoc] }
    have hτ_inj : Function.Injective τHom := fun x y hxy ↦ by
      have hlam_eq : lamVal x = lamVal y := by
        have h1 := congrArg lam hxy; change lam (τFun x) = lam (τFun y) at h1
        rw [hlam_τ, hlam_τ] at h1; exact congrArg (fun u ↦ (Multiplicative.toAdd u).val) h1
      have hcomm_eq' : ⁅x, w ^ lamVal x⁆ = ⁅y, w ^ lamVal x⁆ := by
        rw [commutatorElement_pow_right_of_commutator_le_center hc,
          commutatorElement_pow_right_of_commutator_le_center hc, ← commutatorElement_inv w x,
          ← commutatorElement_inv w y, hcomm_eq x, hcomm_eq y, hlam_eq]
      change x * w ^ lamVal x * (⁅x, w ^ lamVal x⁆ ^ h)⁻¹ =
        y * w ^ lamVal y * (⁅y, w ^ lamVal y⁆ ^ h)⁻¹ at hxy
      rw [← hlam_eq] at hxy; rw [← hcomm_eq'] at hxy; exact mul_right_cancel (mul_right_cancel hxy)
    let τ : MulAut G := MulEquiv.ofBijective τHom (Finite.injective_iff_bijective.mp hτ_inj)
    have hτ_cent := hG.centralAutSubgroup_eq_top ▸ Subgroup.mem_top τ
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : G, lam y₀ ≠ 1 := by
      by_contra h1; push Not at h1; apply hφw_ne; apply MonoidHom.ext; intro g
      apply Subtype.ext; change ⁅w, g⁆ = 1
      rw [hcomm_eq g, show lamVal g = 0 by simp [lamVal, h1 g], pow_zero]
    have hmemZ := (MulAut.mem_centralAutSubgroup_iff.mp hτ_cent) y₀
    have hw_pow_mem : w ^ lamVal y₀ ∈ Subgroup.center G := by
      have heq : y₀⁻¹ * τ y₀ = w ^ lamVal y₀ * (⁅y₀, w ^ lamVal y₀⁆ ^ h)⁻¹ := by
        change y₀⁻¹ * (y₀ * w ^ lamVal y₀ * (⁅y₀, w ^ lamVal y₀⁆ ^ h)⁻¹) = _; group
      rw [heq] at hmemZ; simpa using (Subgroup.center G).mul_mem hmemZ
        ((Subgroup.center G).inv_mem (inv_mem (pow_mem (comm_mem_center hc y₀ (w ^ lamVal y₀)) h)))
    have hpos : 0 < lamVal y₀ := Nat.pos_of_ne_zero fun h0 ↦ hy₀ <|
      Multiplicative.toAdd.injective (ZMod.val_injective p (by simpa [lamVal] using h0))
    have hcop : Nat.Coprime (lamVal y₀) p := (hp.coprime_iff_not_dvd.mpr fun hd ↦
      absurd (Nat.le_of_dvd hpos hd) (not_le_of_gt (ZMod.val_lt _))).symm
    have heq : w = (w ^ lamVal y₀) ^ (lamVal y₀).gcdA p * (w ^ p) ^ (lamVal y₀).gcdB p := by
      have huv := Nat.gcd_eq_gcd_ab (lamVal y₀) p; rw [hcop.gcd_eq_one, Nat.cast_one] at huv
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast w p, ← zpow_mul, ← zpow_add, ← huv, zpow_one]
    rw [heq, hwp, one_zpow, mul_one] at hwZ; exact hwZ ((Subgroup.center G).zpow_mem hw_pow_mem _)
/-- **Earnley's theorem (Frattini subgroup)**: `frattini G` of a finite Miller odd-`p`-group
is not cyclic. -/
theorem IsMillerGroup.not_isCyclic_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) (hG : IsMillerGroup G) :
    ¬ IsCyclic (frattini G) := by
  intro _; have hp : p.Prime := Fact.out; have hnotZ := hG.not_isCyclic_center hp2 hP
  have hnot_ohm : ¬ IsCyclic ↥((⊤ : Subgroup (Subgroup.center G)).ohm p 1) := fun _ ↦
    hnotZ (isCyclic_of_natCard_top_ohm_one_le (hP.to_subgroup _) (Nat.le_of_dvd hp.pos (by
      rw [← IsCyclic.exponent_eq_card]; exact Monoid.exponent_dvd_of_forall_pow_eq_one fun ⟨_, hx⟩ ↦
        Subtype.ext <| by simpa [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp hx)))
  have hnot_le : ¬ (Subgroup.center G).ohm p 1 ≤ frattini G := fun hle ↦ by
    let incl : ↥((⊤ : Subgroup (Subgroup.center G)).ohm p 1) →* frattini G :=
      { toFun := fun x ↦ ⟨(x.val : G), hle
          (Subgroup.mem_ohm_of_pow_eq_one x.val.property <| congrArg
          Subtype.val (Subgroup.mem_top_ohm_iff_pow_eq_one.mp x.property))⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective incl := fun _ _ hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : frattini G ↦ (z : G)) hxy))
    exact hnot_ohm ((MulEquiv.ofBijective incl.rangeRestrict
      ⟨fun _ _ hxy ↦ hinj (congrArg Subtype.val hxy), incl.rangeRestrict_surjective⟩).isCyclic.mpr
      inferInstance)
  rw [Subgroup.ohm_le_iff] at hnot_le; push Not at hnot_le
  obtain ⟨z, hzZ, hzpow, hzΦ⟩ := hnot_le; rw [pow_one] at hzpow
  obtain ⟨M, hM, hzM⟩ : ∃ M : Subgroup G, IsCoatom M ∧ z ∉ M := by
    by_contra h1; push Not at h1; apply hzΦ
    rw [frattini, Order.radical, Subgroup.mem_iInf]; intro M; rw [Subgroup.mem_iInf]; exact h1 M
  have : IsNilpotent G := hP.isNilpotent
  obtain ⟨hMnorm, -⟩ := hP.normal_and_index_eq_prime_of_isCoatom hM
  let Z₀ := Subgroup.zpowers z; have hz_ne : z ≠ 1 := fun h1 ↦ hzM (h1 ▸ M.one_mem)
  have hZ₀_card : Nat.card Z₀ = p := by rw [Nat.card_zpowers]; exact orderOf_eq_prime hzpow hz_ne
  have hZ₀_disj : Disjoint Z₀ M := disjoint_iff_inf_le.mpr fun x ⟨hxZ, hxM⟩ ↦ by
    by_contra hx1; rcases hp.eq_one_or_self_of_dvd _ (hZ₀_card ▸ Subgroup.card_dvd_of_le
      (inf_le_left : Z₀ ⊓ M ≤ Z₀)) with h1 | hp'
    · exact hx1 (Subgroup.mem_bot.mp (Subgroup.eq_bot_of_card_eq _ h1 ▸ ⟨hxZ, hxM⟩))
    · exact hzM ((Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hZ₀_card, hp']) |>.symm ▸
        Subgroup.mem_zpowers z : z ∈ Z₀ ⊓ M).2)
  have hZ₀_sup : Z₀ ⊔ M = ⊤ := (hM.le_iff.mp le_sup_right).resolve_right fun hsup ↦
    hzM ((le_trans le_sup_left hsup.le) (Subgroup.mem_zpowers z))
  exact hz_ne (Subgroup.mem_bot.mp (hG.no_abelian_directFactor hp2 hP
    ⟨M, Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzZ), hMnorm, hZ₀_disj, hZ₀_sup⟩
    inferInstance ▸ Subgroup.mem_zpowers z))
end MillerGroup
end Group

/-! ### 4. The Curran–McCaughan Theorem -/
namespace MulAut
section CurranMcCaughan
private noncomputable def zmodProdMonoidHomEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) [∀ i, NeZero (n i)] (C : Type*) [CommGroup C] :
    ((∀ i : ι, Multiplicative (ZMod (n i))) →* C) ≃
      (∀ i : ι, ↥(powMonoidHom (n i) : C →* C).ker) where
  toFun f i := ⟨f (Pi.mulSingle i (Multiplicative.ofAdd 1)), by
    rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, ← Pi.mulSingle_pow, ← ofAdd_nsmul,
      nsmul_one, ZMod.natCast_self, ofAdd_zero, Pi.mulSingle_one, map_one]⟩
  invFun g :=
    { toFun := fun x ↦ ∏ i : ι, zmodPowerHom (n i) (g i).val
        (by rw [← powMonoidHom_apply (n i)]; exact MonoidHom.mem_ker.mp (g i).property) (x i)
      map_one' := by simp, map_mul' := fun x y ↦ by simp [Finset.prod_mul_distrib] }
  left_inv f := MonoidHom.ext fun x ↦ by
    conv_rhs => rw [← Finset.univ_prod_mulSingle x, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi : x i = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd (x i)).val := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    change zmodPowerHom (n i) (f (Pi.mulSingle i (Multiplicative.ofAdd 1))) _ (x i) = _
    conv_lhs => rw [hxi, map_pow, zmodPowerHom_ofAdd_one]
    conv_rhs => rw [hxi, Pi.mulSingle_pow, map_pow]
  right_inv g := funext fun i ↦ Subtype.ext <| by
    change (∏ j : ι, zmodPowerHom (n j) (g j).val _ (Pi.mulSingle
      (M := fun k ↦ Multiplicative (ZMod (n k))) i (Multiplicative.ofAdd 1) j)) = (g i).val
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.mulSingle_eq_of_ne hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.mulSingle_eq_same, zmodPowerHom_ofAdd_one]
private lemma natCard_monoidHom_le_of_isCyclic {Q C : Type*} [CommGroup Q] [Finite Q]
    [Group C] [Finite C] [IsCyclic C] : Nat.card (Q →* C) ≤ Nat.card Q := by
  classical
  let _ := IsCyclic.commGroup (α := C)
  obtain ⟨ι, _, n, hn1, ⟨eQ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  have : ∀ i : ι, NeZero (n i) := fun i ↦ ⟨by have := hn1 i; omega⟩
  have heq1 : (Q →* C) ≃ ((∀ i : ι, Multiplicative (ZMod (n i))) →* C) :=
    ⟨fun f ↦ f.comp eQ.symm.toMonoidHom, fun g ↦ g.comp eQ.toMonoidHom,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  rw [Nat.card_congr (heq1.trans (zmodProdMonoidHomEquiv n C)), Nat.card_pi,
    Nat.card_congr eQ.toEquiv, Nat.card_pi]
  refine Finset.prod_le_prod fun i _ ↦ ?_; rw [IsCyclic.card_powMonoidHom_ker]
  exact (Nat.gcd_le_right _ (lt_trans Nat.zero_lt_one (hn1 i))).trans_eq
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
private lemma natCard_lt_monoidHom_of_not_isCyclic {p : ℕ} [Fact p.Prime] {Q C : Type*}
    [CommGroup Q] [Finite Q] [Nontrivial Q] [CommGroup C] [Finite C] [Nontrivial C]
    (hQ : IsPGroup p Q) (hC : IsPGroup p C) (hexp : Monoid.exponent Q ∣ Monoid.exponent C)
    (hnot : ¬ IsCyclic C) : Nat.card Q < Nat.card (Q →* C) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨ι, _, n, hn1, ⟨eQ⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Q
  obtain ⟨κ, _, m, hm1, ⟨eC⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite C
  choose a ha1 ha_eq using isPGroup_zmod_prod_factors hQ hn1 eQ
  choose b hb1 hb_eq using isPGroup_zmod_prod_factors hC hm1 eC
  have hne_i : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h
    have := eQ.toEquiv.subsingleton; exact false_of_nontrivial_of_subsingleton Q
  have hne_k : Nonempty κ := by
    by_contra h; rw [not_nonempty_iff] at h
    have := eC.toEquiv.subsingleton; exact false_of_nontrivial_of_subsingleton C
  have hcard_k : 2 ≤ Fintype.card κ := by
    by_contra hlt; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : Fintype.card κ ≤ 1)
      with h0 | h1
    · exact not_nonempty_iff.mpr (Fintype.card_eq_zero_iff.mp h0) hne_k
    · obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp h1; have : Unique κ := ⟨⟨j₀⟩, hj₀⟩
      exact hnot ((eC.trans (MulEquiv.piUnique fun j ↦
        Multiplicative (ZMod (m j)))).symm.isCyclic.mp inferInstance)
  obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have : ∀ j : κ, NeZero (m j) := fun j ↦ ⟨by have := hm1 j; omega⟩
  have : ∀ i : ι, NeZero (n i) := fun i ↦ ⟨by have := hn1 i; omega⟩
  have hexpC : Monoid.exponent C ∣ p ^ b j₀ := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro c; apply eC.injective
    rw [map_pow, map_one]; funext j
    obtain ⟨t, ht⟩ : m j ∣ p ^ b j₀ := hb_eq j ▸ pow_dvd_pow p (hj₀_max j (Finset.mem_univ j))
    rw [Pi.pow_apply, Pi.one_apply, ← ofAdd_toAdd (eC c j), ← ofAdd_nsmul, nsmul_eq_mul,
      ← ZMod.natCast_zmod_val (Multiplicative.toAdd (eC c j)), ← Nat.cast_mul, mul_comm, ht,
      Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, ofAdd_zero]
  have ha_le (i : ι) : a i ≤ b j₀ := by
    let x := eQ.symm (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i))))
    have hx := congrFun (congrArg eQ
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (hexp.trans hexpC) x)) i
    simp only [x, map_pow, eQ.apply_symm_apply, map_one, Pi.pow_apply, Pi.mulSingle_eq_same,
      Pi.one_apply, ← ofAdd_nsmul, nsmul_one] at hx
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ b j₀) (n i)).mp (Multiplicative.ofAdd.injective hx)
    rw [ha_eq i] at hdvd; exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have heq : (Q →* C) ≃ ∀ j : κ, ((∀ i : ι, Multiplicative (ZMod (n i))) →*
      Multiplicative (ZMod (m j))) :=
    ⟨fun f j ↦ (Pi.evalMonoidHom _ j).comp (eC.toMonoidHom.comp (f.comp eQ.symm.toMonoidHom)),
      fun g ↦ eC.symm.toMonoidHom.comp ((MonoidHom.pi g).comp eQ.toMonoidHom),
      fun _ ↦ by ext x; apply eC.injective; ext j; simp, fun _ ↦ by funext j; ext x; simp⟩
  have hcard_hom : Nat.card (Q →* C) = ∏ j : κ, ∏ i : ι, (m j).gcd (n i) := by
    rw [Nat.card_congr heq, Nat.card_pi]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.card_congr (zmodProdMonoidHomEquiv n (Multiplicative (ZMod (m j)))), Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [IsCyclic.card_powMonoidHom_ker, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hslice_j₀ : (∏ i : ι, (m j₀).gcd (n i)) = Nat.card Q := by
    rw [Nat.card_congr eQ.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [hb_eq j₀, ha_eq i, Nat.gcd_eq_right (pow_dvd_pow p (ha_le i)),
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : κ, j₁ ≠ j₀ := by
    by_contra h1; push Not at h1
    have := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y ↦ (h1 x).trans (h1 y).symm⟩; omega
  obtain ⟨i₀⟩ := hne_i
  have hpos_all (j : κ) (i : ι) : 0 < (m j).gcd (n i) :=
    Nat.gcd_pos_of_pos_left _ (lt_trans Nat.zero_lt_one (hm1 j))
  have hprod_j₁ : p ≤ ∏ i : ι, (m j₁).gcd (n i) := by
    have hdvd : p ≤ (m j₁).gcd (n i₀) := by
      rw [hb_eq j₁, ha_eq i₀]
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos _)) (Nat.dvd_gcd
        (dvd_pow_self p (by have := hb1 j₁; omega)) (dvd_pow_self p (by have := ha1 i₀; omega)))
    exact hdvd.trans (Finset.single_le_prod (f := fun i ↦ (m j₁).gcd (n i))
      (fun i _ ↦ hpos_all j₁ i) (Finset.mem_univ i₀))
  have hge_mul : Nat.card Q * p ≤ Nat.card (Q →* C) := by
    rw [hcard_hom, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) _
        (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩), hslice_j₀]
    exact Nat.mul_le_mul_left _ (le_trans hprod_j₁ (Nat.le_mul_of_pos_right _
      (Finset.prod_pos fun j _ ↦ Finset.prod_pos fun i _ ↦ hpos_all j i)))
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right Nat.card_pos hp.one_lt) hge_mul
private def mulCenterHom {G : Type*} [Group G] (f : G →* Subgroup.center G) : G →* G where
  toFun g := g * (f g : G)
  map_one' := by simp
  map_mul' x y := by
    have hc := (Subgroup.mem_center_iff.mp (f x).property y).symm
    rw [map_mul, Subgroup.coe_mul]; simp only [mul_assoc]
    rw [← mul_assoc y (f x : G), ← hc, mul_assoc]
private def centralAutOfHom {G : Type*} [Group G]
    (f : (G ⧸ Subgroup.center G) →* Subgroup.center G) : MulAut G where
  toFun g := g * (f (g : G ⧸ Subgroup.center G) : G)
  invFun g := g * ((f (g : G ⧸ Subgroup.center G) : G))⁻¹
  left_inv g := by
    dsimp only; rw [show ((g * (f (g : G ⧸ Subgroup.center G) : G) : G) :
      G ⧸ Subgroup.center G) = g from by rw [QuotientGroup.mk_mul,
        (QuotientGroup.eq_one_iff _).mpr
            (f _).property, mul_one], mul_assoc, mul_inv_cancel, mul_one]
  right_inv g := by
    dsimp only; rw [show ((g * ((f (g : G ⧸ Subgroup.center G) : G))⁻¹ : G) :
      G ⧸ Subgroup.center G) = g from by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff _).mpr
            (f _).property, inv_one, mul_one], mul_assoc, inv_mul_cancel,
      mul_one]
  map_mul' := (mulCenterHom (f.comp (QuotientGroup.mk' (Subgroup.center G)))).map_mul
private lemma centralAutOfHom_mem {G : Type*} [Group G]
    (f : (G ⧸ Subgroup.center G) →* Subgroup.center G) :
    centralAutOfHom f ∈ centralAutSubgroup G := by
  rw [mem_centralAutSubgroup_iff]; intro g
  change g⁻¹ * (g * (f (g : G ⧸ Subgroup.center G) : G)) ∈ Subgroup.center G
  rw [inv_mul_cancel_left]; exact (f _).property
private lemma centralAutOfHom_injective {G : Type*} [Group G] :
    Function.Injective (fun f : (G ⧸ Subgroup.center G) →* Subgroup.center G ↦
      (⟨centralAutOfHom f, centralAutOfHom_mem f⟩ : centralAutSubgroup G)) := fun f₁ f₂ h ↦ by
  apply MonoidHom.ext; intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg := congrArg (fun φ : centralAutSubgroup G ↦ φ.val g) h
  change g * (f₁ (g : G ⧸ Subgroup.center G) : G) =
    g * (f₂ (g : G ⧸ Subgroup.center G) : G) at hg; exact Subtype.ext (mul_left_cancel hg)
/-- **Curran–McCaughan theorem (sufficient direction)**: if `center G = commutator G` and
`IsCyclic (Subgroup.center G)` for finite `G`, then `centralAutSubgroup G = innerAut G`. -/
theorem centralAutSubgroup_eq_innerAut_of_center_eq_commutator_of_isCyclic {G : Type*} [Group G]
    [Finite G] (hZ : Subgroup.center G = commutator G) (hcyc : IsCyclic (Subgroup.center G)) :
    centralAutSubgroup G = innerAut G := by
  classical
  have hle : innerAut G ≤ centralAutSubgroup G :=
    (innerAut_le_centralAutSubgroup_iff G).mpr hZ.symm.le
  have : IsMulCommutative (G ⧸ Subgroup.center G) :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr hZ.symm.le
  let toHom : centralAutSubgroup G → ((G ⧸ Subgroup.center G) →* Subgroup.center G) :=
    fun ⟨φ, hφ⟩ ↦ QuotientGroup.lift (Subgroup.center G) ⟨⟨fun g ↦
      ⟨g⁻¹ * φ g, mem_centralAutSubgroup_iff.mp hφ g⟩, Subtype.ext (by simp)⟩, fun a b ↦
        Subtype.ext <| by
          calc (a * b)⁻¹ * φ (a * b) = b⁻¹ * (a⁻¹ * φ a) * φ b := by rw [map_mul]; group
            _ = (a⁻¹ * φ a) * (b⁻¹ * φ b) := by
                rw [Subgroup.mem_center_iff.mp (mem_centralAutSubgroup_iff.mp hφ a) b⁻¹]; group⟩
      fun z hz ↦ Group.Abelianization.commutator_le_ker _ (hZ ▸ hz)
  have hinj : Function.Injective toHom := fun ⟨φ₁, _⟩ ⟨φ₂, _⟩ h ↦ Subtype.ext <|
    MulEquiv.ext fun g ↦ mul_left_cancel (a := g⁻¹) (by
      have hg := congrArg (fun f : (G ⧸ Subgroup.center G) →* Subgroup.center G ↦
        (f (g : G ⧸ Subgroup.center G) : G)) h
      simpa [toHom] using hg)
  have : Finite ((G ⧸ Subgroup.center G) →* Subgroup.center G) := Finite.of_injective
    (fun (f : (G ⧸ Subgroup.center G) →* Subgroup.center G) (x : G ⧸ Subgroup.center G) ↦ f x)
    DFunLike.coe_injective
  exact (Subgroup.eq_of_le_of_card_ge hle ((Nat.card_le_card_of_injective toHom hinj).trans
    (natCard_monoidHom_le_of_isCyclic.trans
      (Nat.card_congr (quotientCenterMulEquivInnerAut G).toEquiv).le))).symm
/-- **Curran–McCaughan theorem (necessary direction)**: if a finite `p`-group `G` (`p` prime)
satisfies `MulAut.centralAutSubgroup G = MulAut.innerAut G` and either `¬ IsMulCommutative G` or
`p ≠ 2`, then `Subgroup.center G = commutator G` and `IsCyclic (Subgroup.center G)`. -/
theorem center_eq_commutator_and_isCyclic_of_centralAutSubgroup_eq_innerAut {G : Type*} [Group G]
    [Finite G] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p G)
    (heq : centralAutSubgroup G = innerAut G) (hsep : ¬ IsMulCommutative G ∨ p ≠ 2) :
    Subgroup.center G = commutator G ∧ IsCyclic (Subgroup.center G) := by
  classical
  have hp : p.Prime := Fact.out
  by_cases hcomm : IsMulCommutative G
  · have hp2 : p ≠ 2 := hsep.resolve_left (not_not.mpr hcomm)
    by_cases hsub : Subsingleton G
    · exact ⟨by rw [Subgroup.center_eq_top, commutator_eq_bot]; exact Subsingleton.elim _ _,
        inferInstance⟩
    · exfalso; rw [not_subsingleton_iff_nontrivial] at hsub
      let invG : MulAut G :=
        { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv
          map_mul' := fun _ _ ↦ by rw [mul_inv, mul_comm'] }
      have hmem : invG ∈ innerAut G :=
        heq ▸ (centralAutSubgroup_eq_top_of_isMulCommutative G ▸ Subgroup.mem_top _)
      rw [innerAut_eq_bot_of_commGroup, Subgroup.mem_bot] at hmem
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p
        (hP.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
      have hx2 : x ^ 2 = 1 := by
        have hinv : invG x = (1 : MulAut G) x := DFunLike.congr_fun hmem x
        change x⁻¹ = x at hinv
        calc x ^ 2 = x * x := sq _
          _ = x * x⁻¹ := by rw [hinv]
          _ = 1 := mul_inv_cancel _
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hx ▸ orderOf_dvd_of_pow_eq_one hx2))
  · have hc : commutator G ≤ Subgroup.center G :=
      (innerAut_le_centralAutSubgroup_iff G).mp heq.symm.le
    have : IsMulCommutative (G ⧸ Subgroup.center G) :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := Subgroup.center G)).mpr hc
    have : Nontrivial G := by
      by_contra hs; rw [not_nontrivial_iff_subsingleton] at hs; exact hcomm inferInstance
    have : Nontrivial (G ⧸ Subgroup.center G) := QuotientGroup.nontrivial_iff.mpr fun ht ↦
      hcomm (Subgroup.center_eq_top_iff.mp ht)
    have : Nontrivial (Subgroup.center G) := hP.center_nontrivial
    have hexp_dvd :
        Monoid.exponent (G ⧸ Subgroup.center G) ∣ Monoid.exponent (Subgroup.center G) := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]; intro y
      exact (commutatorElement_eq_one_iff_mul_comm.mp (by
        rw [commutatorElement_pow_left_of_commutator_le_center hc]
        exact congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨⁅g, y⁆,
          comm_mem_center hc g y⟩ : Subgroup.center G)))).symm
    have hcycZ : IsCyclic (Subgroup.center G) := by
      by_contra hnotZ
      have hlt := natCard_lt_monoidHom_of_not_isCyclic
        (hP.to_quotient _) (hP.to_subgroup _) hexp_dvd hnotZ
      have hle_c := Nat.card_le_card_of_injective _ (centralAutOfHom_injective (G := G))
      rw [heq, (Nat.card_congr (quotientCenterMulEquivInnerAut G).toEquiv).symm] at hle_c
      exact hlt.not_ge hle_c
    refine ⟨le_antisymm ?_ hc, hcycZ⟩; by_contra hnot_le
    have hlt_ZC : commutator G < Subgroup.center G := lt_of_le_of_ne hc fun h ↦ hnot_le h.symm.le
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (Subgroup.center G))
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup (commutator G))
    have hm1 : 1 ≤ m := by
      by_contra hm0; have hm' : m = 0 := by omega
      rw [hm', pow_zero] at hm
      exact hcomm ((commutator_eq_bot_iff G).mp (Subgroup.eq_bot_of_card_eq _ hm))
    have hmk : m < k := by
      by_contra hle_km; exact hlt_ZC.ne (Subgroup.eq_of_le_of_card_ge hc
        (by rw [hk, hm]; exact Nat.pow_le_pow_right hp.pos (by omega)))
    have hexp_ab : Monoid.exponent (G ⧸ commutator G) ∣ p ^ k := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hgm : g ^ (p ^ m) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun y ↦
        (commutatorElement_eq_one_iff_mul_comm.mp (by
          rw [commutatorElement_pow_left_of_commutator_le_center hc]
          simpa [hm] using congrArg Subtype.val (pow_card_eq_one' (x := (⟨⁅g, y⁆,
            _root_.commutator_def G ▸ Subgroup.commutator_mem_commutator (by simp)
              (by simp)⟩ : commutator G))))).symm
      have hquot_card : Nat.card (↥(Subgroup.center G) ⧸
          (commutator G).subgroupOf (Subgroup.center G)) = p ^ (k - m) := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
          ((commutator G).subgroupOf (Subgroup.center G))
        rw [hk, show Nat.card ↥((commutator G).subgroupOf (Subgroup.center G)) = p ^ m from
          hm ▸ Nat.card_congr (Subgroup.subgroupOfEquivOfLe hc).toEquiv] at hmul
        exact mul_right_cancel₀ (pow_ne_zero m hp.ne_zero)
          (hmul.symm.trans (by rw [← pow_add, Nat.sub_add_cancel hmk.le]))
      have hcos : ((⟨g ^ (p ^ m), hgm⟩ : Subgroup.center G) ^ (p ^ (k - m))) ∈
          (commutator G).subgroupOf (Subgroup.center G) := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hquot_card]; exact pow_card_eq_one'
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow, Subgroup.coe_mk, ← pow_mul, ← pow_add,
        Nat.add_sub_cancel' hmk.le] at hcos; exact hcos
    obtain ⟨z, hzZ, hzC⟩ : ∃ z ∈ Subgroup.center G, z ∉ commutator G := by
      by_contra h1; push Not at h1; exact hnot_le h1
    obtain ⟨ι, _, n, hn1, ⟨eA⟩⟩ :=
      CommGroup.equiv_prod_multiplicative_zmod_of_finite (G ⧸ commutator G)
    have hne1 : eA (z : G ⧸ commutator G) ≠ 1 := fun h1 ↦ hzC <|
      (QuotientGroup.eq_one_iff z).mp (eA.injective (h1.trans (map_one eA).symm))
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, eA (z : G ⧸ commutator G) i₀ ≠ 1 := by
      by_contra h1; push Not at h1; exact hne1 (funext fun i ↦ h1 i)
    have : NeZero (n i₀) := ⟨by have := hn1 i₀; omega⟩
    have hi₀_dvd : n i₀ ∣ p ^ k := by
      let q₀ := eA.symm (Pi.mulSingle i₀ (Multiplicative.ofAdd (1 : ZMod (n i₀))))
      have hci := congrFun (congrArg eA
        (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp_ab q₀)) i₀
      simp only [q₀, map_pow, eA.apply_symm_apply, map_one, Pi.pow_apply, Pi.mulSingle_eq_same,
        Pi.one_apply, ← ofAdd_nsmul, nsmul_one] at hci
      exact (ZMod.natCast_eq_zero_iff (p ^ k) (n i₀)).mp (Multiplicative.ofAdd.injective hci)
    obtain ⟨a, ha_le, ha_eq⟩ := (Nat.dvd_prime_pow hp).mp hi₀_dvd
    obtain ⟨z₀, hz₀⟩ := IsCyclic.exists_generator (α := Subgroup.center G)
    have hord_z₀ : orderOf z₀ = p ^ k := (orderOf_eq_card_of_forall_mem_zpowers hz₀).trans hk
    let w₀ : Subgroup.center G := z₀ ^ (p ^ (k - a))
    have hw₀_pow : w₀ ^ (n i₀) = 1 := by dsimp only [w₀]; rw [ha_eq, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel ha_le, ← hord_z₀, pow_orderOf_eq_one]
    have hord_w₀ : orderOf w₀ = n i₀ := by rw [orderOf_pow, hord_z₀,
      Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le k a)),
      Nat.pow_div (Nat.sub_le k a) hp.pos, Nat.sub_sub_self ha_le, ha_eq]
    let g_inj := zmodPowerHom (n i₀) w₀ hw₀_pow
    let f : G →* Subgroup.center G := g_inj.comp ((Pi.evalMonoidHom _ i₀).comp
      (eA.toMonoidHom.comp (QuotientGroup.mk' (commutator G))))
    have hfz : f z ≠ 1 := fun h1 ↦
      hi₀ (zmodPowerHom_injective hord_w₀ (h1.trans (map_one g_inj).symm))
    obtain ⟨c, hc_eq⟩ : ∃ c : ℕ, f (z₀ : G) = z₀ ^ c := by
      obtain ⟨cℤ, hcℤ⟩ := Subgroup.mem_zpowers_iff.mp (hz₀ (f (z₀ : G)))
      have hnn := Int.emod_nonneg cℤ (Int.natCast_pos.mpr (pow_pos hp.pos k)).ne'
      have hcmod : z₀ ^ (cℤ % ((p ^ k : ℕ) : ℤ)).toNat = z₀ ^ cℤ := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn, zpow_eq_zpow_iff_modEq, hord_z₀]
        exact Int.mod_modEq cℤ (p ^ k : ℕ)
      exact ⟨(cℤ % ((p ^ k : ℕ) : ℤ)).toNat, (hcmod.trans hcℤ).symm⟩
    obtain ⟨f', c', hc'_eq, hpc', z₁, hz₁⟩ :
        ∃ (f' : G →* Subgroup.center G) (c' : ℕ), f' (z₀ : G) = z₀ ^ c' ∧ p ∣ c' ∧
          ∃ z₁ : Subgroup.center G, f' (z₁ : G) ≠ 1 := by
      by_cases hpc : p ∣ c
      · exact ⟨f, c, hc_eq, hpc, ⟨z, hzZ⟩, hfz⟩
      · refine ⟨(powMonoidHom p).comp f, p * c, ?_, dvd_mul_right p c, z₀, fun h1 ↦ hpc ?_⟩
        · simp [hc_eq, ← pow_mul, mul_comm c p]
        · rw [MonoidHom.comp_apply, powMonoidHom_apply, hc_eq, ← pow_mul, mul_comm c p] at h1
          have hdvd : p ^ k ∣ p * c := hord_z₀ ▸ orderOf_dvd_of_pow_eq_one h1
          rw [show p ^ k = p * p ^ (k - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]] at hdvd
          exact dvd_trans (dvd_pow_self p (by omega : k - 1 ≠ 0))
            ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd)
    have hcop' : Nat.Coprime (c' + 1) (p ^ k) := (hp.coprime_iff_not_dvd.mpr fun hd ↦
      hp.not_dvd_one ((Nat.dvd_add_right hpc').mp hd)).symm.pow_right k
    have hφ_inj : Function.Injective (mulCenterHom f') := by
      rw [injective_iff_map_eq_one]; intro g hg; change g * (f' g : G) = 1 at hg
      have hgZ : g ∈ Subgroup.center G :=
        (eq_inv_of_mul_eq_one_left hg) ▸ (Subgroup.center G).inv_mem (f' g).property
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hz₀ ⟨g, hgZ⟩)
      have hg' : (⟨g, hgZ⟩ : Subgroup.center G) = z₀ ^ t := ht.symm
      have hfg : f' g = z₀ ^ (t * (c' : ℤ)) := by
        have h1 : f' g = f' (z₀ ^ t : Subgroup.center G) :=
          congrArg (fun u : Subgroup.center G ↦ f' (u : G)) hg'
        rw [h1, Subgroup.coe_zpow, map_zpow, hc'_eq, ← zpow_natCast, ← zpow_mul, mul_comm]
      have h1 : z₀ ^ (t * (c' + 1 : ℤ)) = 1 := by
        have hmul : (⟨g, hgZ⟩ : Subgroup.center G) * f' g = 1 := Subtype.ext hg
        rwa [hg', hfg, ← zpow_add, show t + t * (c' : ℤ) = t * (c' + 1 : ℤ) by ring] at hmul
      have hdvd := orderOf_dvd_iff_zpow_eq_one.mpr h1; rw [hord_z₀] at hdvd
      have hcopℤ : IsCoprime (c' + 1 : ℤ) ((p ^ k : ℕ) : ℤ) := by exact_mod_cast hcop'
      exact congrArg Subtype.val (hg'.trans (orderOf_dvd_iff_zpow_eq_one.mp
        (hord_z₀ ▸ hcopℤ.symm.dvd_of_dvd_mul_right hdvd)))
    let φ : MulAut G :=
      MulEquiv.ofBijective (mulCenterHom f') (Finite.injective_iff_bijective.mp hφ_inj)
    have hφ_cent : φ ∈ centralAutSubgroup G := by
      rw [mem_centralAutSubgroup_iff]; intro g
      change g⁻¹ * (g * (f' g : G)) ∈ Subgroup.center G; rw [inv_mul_cancel_left]; exact
          (f' g).property
    obtain ⟨x, hx⟩ := (mem_innerAut_iff).mp (heq ▸ hφ_cent)
    have hfix : φ (z₁ : G) = z₁ := by
      rw [← hx, conj_apply]; exact
          (Subgroup.mem_center_iff.mp z₁.property x).symm ▸ by simp [mul_assoc]
    exact hz₁ (Subtype.ext (mul_left_cancel (a := (z₁ : G)) (by
      change φ (z₁ : G) = (z₁ : G) * 1; rw [hfix, mul_one])))
/-- **Curran–McCaughan theorem (odd-prime equivalence)**: for a finite odd-prime `p`-group `G`,
`centralAutSubgroup G = innerAut G ↔ Subgroup.center G = commutator G ∧ IsCyclic (center G)`. -/
theorem centralAutSubgroup_eq_innerAut_iff {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) :
    centralAutSubgroup G = innerAut G ↔
      Subgroup.center G = commutator G ∧ IsCyclic (Subgroup.center G) :=
  ⟨fun h ↦ center_eq_commutator_and_isCyclic_of_centralAutSubgroup_eq_innerAut hP h (Or.inr hp2),
    fun ⟨hZ, hcyc⟩ ↦ centralAutSubgroup_eq_innerAut_of_center_eq_commutator_of_isCyclic hZ hcyc⟩
end CurranMcCaughan
end MulAut
namespace Group
/-- Combining Earnley's theorem and the Curran–McCaughan theorem, every finite Miller `p`-group
(`p` odd prime) admits a non-inner central automorphism (and hence `MulAut.innerAut G ≠ ⊤`). -/
theorem IsMillerGroup.exists_centralAutSubgroup_notMem_innerAut {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) (hG : IsMillerGroup G) :
    ∃ φ : MulAut G, φ ∈ MulAut.centralAutSubgroup G ∧ φ ∉ MulAut.innerAut G := by
  by_contra h1; push Not at h1
  have heq : MulAut.centralAutSubgroup G = MulAut.innerAut G :=
    le_antisymm (fun φ hφ ↦ h1 φ hφ)
      ((MulAut.innerAut_le_centralAutSubgroup_iff G).mpr hG.commutator_le_center)
  exact hG.not_isCyclic_center hp2 hP
    ((MulAut.centralAutSubgroup_eq_innerAut_iff hp2 hP).mp heq).2
end Group

/-! ### 5. Direct-Factor Decomposition, Fitting's Lemma, and Bidwell–Curran–McCaughan -/
namespace Group
/-- `HasNoCommonDirectFactor A B` holds iff isomorphic direct factors of `A, B` are trivial. -/
@[expose] def HasNoCommonDirectFactor (A : Type u) (B : Type v) [Group A] [Group B] : Prop :=
  ∀ (H : Subgroup A) (K : Subgroup B),
    H.IsDirectFactor → K.IsDirectFactor → Nonempty (H ≃* K) → H = ⊥
/-- Definitional unfolding of `Group.HasNoCommonDirectFactor`. -/
theorem hasNoCommonDirectFactor_def (A : Type u) (B : Type v) [Group A] [Group B] :
    HasNoCommonDirectFactor A B = (∀ (H : Subgroup A) (K : Subgroup B),
      H.IsDirectFactor → K.IsDirectFactor → Nonempty (H ≃* K) → H = ⊥) := rfl
/-- Characterization of `Group.HasNoCommonDirectFactor`. -/
@[simp, grind =] theorem hasNoCommonDirectFactor_iff {A : Type u} {B : Type v} [Group A] [Group B] :
    HasNoCommonDirectFactor A B ↔ ∀ (H : Subgroup A) (K : Subgroup B),
      H.IsDirectFactor → K.IsDirectFactor → Nonempty (H ≃* K) → H = ⊥ := Iff.rfl
/-- Symmetry of `Group.HasNoCommonDirectFactor`. -/
theorem HasNoCommonDirectFactor.symm {A : Type u} {B : Type v} [Group A] [Group B]
    (h : HasNoCommonDirectFactor A B) : HasNoCommonDirectFactor B A := by
  rintro K H hK hH ⟨e⟩; have hbot : H = ⊥ := h H K hH hK ⟨e.symm⟩
  have : Subsingleton H := by rw [hbot]; infer_instance
  have : Subsingleton K := e.toEquiv.subsingleton; exact Subgroup.eq_bot_of_subsingleton K
/-- In `Group.HasNoCommonDirectFactor`, the right factor `K` is also trivial. -/
theorem HasNoCommonDirectFactor.eq_bot_right {A : Type u} {B : Type v} [Group A] [Group B]
    (h : HasNoCommonDirectFactor A B) {H : Subgroup A} {K : Subgroup B}
    (hH : H.IsDirectFactor) (hK : K.IsDirectFactor) (he : Nonempty (H ≃* K)) : K = ⊥ :=
  h.symm K H hK hH (he.map MulEquiv.symm)
/-- Product-equivalence characterization of `Group.HasNoCommonDirectFactor` in `Type u`. -/
theorem hasNoCommonDirectFactor_iff_mulEquiv_prod {A B : Type u} [Group A] [Group B] :
    HasNoCommonDirectFactor A B ↔
      ∀ (C A₁ B₁ : Type u) [Group C] [Group A₁] [Group B₁],
        Nonempty (A ≃* C × A₁) → Nonempty (B ≃* C × B₁) → Subsingleton C := by
  constructor
  · rintro h C A₁ B₁ _ _ _ ⟨eA⟩ ⟨eB⟩
    obtain ⟨hH, -, ⟨eHC⟩, -⟩ := Subgroup.isDirectFactor_comap_inl_and_inr eA
    obtain ⟨hK, -, ⟨eKC⟩, -⟩ := Subgroup.isDirectFactor_comap_inl_and_inr eB
    have : Subsingleton ↥((MonoidHom.inl C A₁).range.comap eA.toMonoidHom) := by
      rw [h _ _ hH hK ⟨eHC.trans eKC.symm⟩]; infer_instance
    exact eHC.symm.toEquiv.subsingleton
  · rintro h H K hH hK ⟨e⟩
    obtain ⟨H', -, -, -, -, ⟨eA⟩⟩ := hH.exists_mulEquiv_prod
    obtain ⟨K', -, -, -, -, ⟨eB⟩⟩ := hK.exists_mulEquiv_prod
    have : Subsingleton H := h H H' K' ⟨eA⟩ ⟨eB.trans (e.symm.prodCongr (MulEquiv.refl K'))⟩
    exact Subgroup.eq_bot_of_subsingleton H
/-- If `A` has no nontrivial abelian direct factor and `B` is commutative, then
`HasNoCommonDirectFactor A B`. -/
theorem hasNoCommonDirectFactor_of_no_abelian_directFactor {A : Type u} {B : Type v}
    [Group A] [Group B] (hA : ∀ H : Subgroup A, H.IsDirectFactor → IsMulCommutative H → H = ⊥)
    [IsMulCommutative B] : HasNoCommonDirectFactor A B := fun _ _ hH _ ⟨e⟩ ↦
  hA _ hH ⟨⟨fun _ _ ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
/-- Any finite odd-prime Miller `p`-group has no common direct factor with any abelian group. -/
theorem IsMillerGroup.hasNoCommonDirectFactor {G : Type u} {B : Type v} [Group G] [Finite G]
    [Group B] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : IsPGroup p G) (hG : IsMillerGroup G)
    [IsMulCommutative B] : HasNoCommonDirectFactor G B :=
  hasNoCommonDirectFactor_of_no_abelian_directFactor fun _ hH hcomm ↦
    hG.no_abelian_directFactor hp2 hP hH hcomm
end Group
namespace MonoidHom
section Fitting
variable {G : Type*} [Group G]
/-- `f : G →* G` is *normal* (`MonoidHom.IsNormalEndo`) if `f (g * x * g⁻¹) = g * f x * g⁻¹`. -/
@[expose] def IsNormalEndo (f : G →* G) : Prop := ∀ g x : G, f (g * x * g⁻¹) = g * f x * g⁻¹
/-- Definitional unfolding of `MonoidHom.IsNormalEndo`. -/
theorem isNormalEndo_def (f : G →* G) :
    f.IsNormalEndo = (∀ g x : G, f (g * x * g⁻¹) = g * f x * g⁻¹) := rfl
/-- Characterization of `MonoidHom.IsNormalEndo`. -/
@[simp, grind =] theorem isNormalEndo_iff {f : G →* G} :
    f.IsNormalEndo ↔ ∀ g x : G, f (g * x * g⁻¹) = g * f x * g⁻¹ := Iff.rfl
/-- The range of a normal endomorphism is a normal subgroup. -/
theorem IsNormalEndo.normal_range {f : G →* G} (hf : f.IsNormalEndo) : f.range.Normal where
  conj_mem := by rintro _ ⟨x, rfl⟩ g; exact ⟨g * x * g⁻¹, hf g x⟩
/-- Every iterate `(f ^ n : Monoid.End G)` of a normal endomorphism is a normal endomorphism. -/
theorem IsNormalEndo.pow {f : Monoid.End G} (hf : IsNormalEndo (f : G →* G)) (n : ℕ) :
    IsNormalEndo ((f ^ n : Monoid.End G) : G →* G) := by
  induction n with | zero => exact fun _ _ ↦ rfl | succ n ih =>
    intro g x; change (f ^ (n + 1)) (g * x * g⁻¹) = g * (f ^ (n + 1)) x * g⁻¹
    rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, Function.comp_apply,
      show (f ^ n) (g * x * g⁻¹) = g * (f ^ n) x * g⁻¹ from ih g x]; exact hf g ((f ^ n) x)
private lemma end_pow_succ (f : Monoid.End G) (m : ℕ) (x : G) :
    (f ^ (m + 1)) x = (f ^ m) (f x) := by rw [pow_succ, Monoid.End.coe_mul, Function.comp_apply]
private lemma end_pow_succ' (f : Monoid.End G) (m : ℕ) (x : G) :
    (f ^ (m + 1)) x = f ((f ^ m) x) := by rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply]
private lemma end_pow_add (f : Monoid.End G) (m k : ℕ) (x : G) :
    (f ^ (m + k)) x = (f ^ m) ((f ^ k) x) := by
  rw [pow_add, Monoid.End.coe_mul, Function.comp_apply]
/-- **Fitting's lemma for normal endomorphisms**: for finite `G` and normal endomorphism `f`,
`(f ^ Nat.card G).ker` and `(f ^ Nat.card G).range` give a direct-product decomposition and
the kernels stabilize from `Nat.card G` onward. -/
theorem IsNormalEndo.fitting_decomposition [Finite G] {f : Monoid.End G}
    (hf : IsNormalEndo (f : G →* G)) :
    let n := Nat.card G
    Disjoint (f ^ n).ker (f ^ n).range ∧ (f ^ n).ker ⊔ (f ^ n).range = ⊤ ∧
      (f ^ n).ker.IsDirectFactor ∧ (f ^ n).range.IsDirectFactor ∧
      Nonempty (G ≃* (f ^ n).ker × (f ^ n).range) ∧
      ∀ k : ℕ, (f ^ (n + k)).ker = (f ^ n).ker := by
  classical
  let K (m : ℕ) : Subgroup G := (f ^ m).ker; let R (m : ℕ) : Subgroup G := (f ^ m).range
  have hKmono : ∀ m, K m ≤ K (m + 1) := fun m x hx ↦ by
    change (f ^ (m + 1)) x = 1; rw [end_pow_succ', show (f ^ m) x = 1 from hx, map_one]
  have hKle : ∀ m j, K m ≤ K (m + j) := fun m j ↦ by
    induction j with | zero => exact le_rfl | succ _ ih => exact ih.trans (hKmono _)
  have hKstab : ∀ m, K m = K (m + 1) → ∀ j, K (m + j) = K m := fun m hm j ↦ by
    induction j with | zero => rfl | succ j ih =>
      refine le_antisymm (fun x hx ↦ ?_) (hKle m (j + 1))
      have hfx : f x ∈ K (m + j) := by
        change (f ^ (m + j)) (f x) = 1
        rw [← end_pow_succ, show m + j + 1 = m + (j + 1) by omega]; exact hx
      rw [ih] at hfx; exact hm.symm.le (by change (f ^ (m + 1)) x = 1; rw [end_pow_succ]; exact hfx)
  obtain ⟨m, hm_le, hm_eq⟩ : ∃ m ≤ Nat.card G, K m = K (m + 1) := by
    by_contra hlt; push Not at hlt
    have hcard_ge : ∀ k ≤ Nat.card G, k + 1 ≤ Nat.card ↥(K k) := fun k hk ↦ by
      induction k with | zero => exact Nat.card_pos | succ k ih =>
        have hklt : K k < K (k + 1) := lt_of_le_of_ne (hKmono k) (hlt k (by omega))
        have : Nat.card ↥(K k) < Nat.card ↥(K (k + 1)) := by
          by_contra hge; exact hklt.ne (Subgroup.eq_of_le_of_card_ge hklt.le (by omega))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) this)
    have : Nat.card ↥(K (Nat.card G)) ≤ Nat.card G :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have := hcard_ge (Nat.card G) le_rfl; omega
  set n := Nat.card G
  have hKn_add (k : ℕ) : K (n + k) = K n := (show K (n + k) = K m by
      rw [show n + k = m + (n + k - m) by omega]; exact hKstab m hm_eq _).trans
    (Nat.add_sub_cancel' hm_le ▸ hKstab m hm_eq (n - m)).symm
  have hKn_eq : K (n + n) = K n := hKn_add n
  have hRn_eq : R (n + n) = R n := by
    refine Subgroup.eq_of_le_of_card_ge
      (by rintro _ ⟨x, rfl⟩; exact ⟨(f ^ n) x, (end_pow_add f n n x).symm⟩) ?_
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (K n)
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (K (n + n))
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (f ^ n)).toEquiv] at h1
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange (f ^ (n + n))).toEquiv, hKn_eq] at h2
    exact (mul_right_cancel₀ (Nat.card_pos (α := ↥(K n))).ne' (h1.symm.trans h2)).le
  have hRn_norm : (R n).Normal := (hf.pow n).normal_range
  have hdisj : Disjoint (K n) (R n) := disjoint_iff_inf_le.mpr fun _ ⟨hxK, hxR⟩ ↦ by
    obtain ⟨y, rfl⟩ := hxR
    have hy2n : y ∈ K (n + n) := by
      change (f ^ (n + n)) y = 1; rw [pow_add, Monoid.End.coe_mul, Function.comp_apply]; exact hxK
    rw [hKn_eq] at hy2n; exact Subgroup.mem_bot.mpr hy2n
  have hsup : K n ⊔ R n = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy⟩ : (f ^ n) x ∈ R (n + n) := hRn_eq ▸ ⟨x, rfl⟩
    have hk : x * ((f ^ n) y)⁻¹ ∈ K n := by
      change (f ^ n) (x * ((f ^ n) y)⁻¹) = 1
      rw [map_mul, map_inv, show (f ^ n) ((f ^ n) y) = (f ^ n) x from by
        rw [← Function.comp_apply (f := ⇑(f ^ n)), ← Monoid.End.coe_mul, ← pow_add]; exact hy,
        mul_inv_cancel]
    rw [show x = (x * ((f ^ n) y)⁻¹) * (f ^ n) y by group]; exact Subgroup.mul_mem_sup hk ⟨y, rfl⟩
  exact ⟨hdisj, hsup, ⟨R n, inferInstance, hRn_norm, hdisj, hsup⟩,
    ⟨K n, hRn_norm, inferInstance, hdisj.symm, sup_comm (R n) (K n) ▸ hsup⟩,
    ⟨(Subgroup.prodMulEquivOfNormalDisjoint hdisj hsup).symm⟩, hKn_add⟩
/-- For finite `G` and normal endomorphism `f`, `(f ^ (Nat.card G + k)).ker` equals
`(f ^ Nat.card G).ker` for all `k : ℕ`. -/
theorem IsNormalEndo.ker_pow_card_add_eq [Finite G] {f : Monoid.End G}
    (hf : IsNormalEndo (f : G →* G)) (k : ℕ) :
    (f ^ (Nat.card G + k)).ker = (f ^ Nat.card G).ker :=
  hf.fitting_decomposition.2.2.2.2.2 k
end Fitting
end MonoidHom

/-! ### 6. Bidwell–Curran–McCaughan Direct-Product Theorem and Concrete Witnesses -/
namespace MulAut
section BidwellCurranMcCaughan
variable {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
private lemma bidwell_core (hNC : Group.HasNoCommonDirectFactor A B) (Φ : MulAut (A × B)) :
    Function.Bijective (fun a : A ↦ (Φ (a, 1)).1) ∧
      Function.Bijective (fun b : B ↦ (Φ (1, b)).2) ∧
      (∀ a : A, (Φ (a, 1)).2 ∈ Subgroup.center B) ∧
      (∀ b : B, (Φ (1, b)).1 ∈ Subgroup.center A) := by
  let pL := Φ.toMonoidHom.comp (MonoidHom.inl A B); let pR := Φ.toMonoidHom.comp (MonoidHom.inr A B)
  let qL := Φ.symm.toMonoidHom.comp (MonoidHom.inl A B)
  let qR := Φ.symm.toMonoidHom.comp (MonoidHom.inr A B)
  let α := (MonoidHom.fst A B).comp pL; let β := (MonoidHom.snd A B).comp pL
  let γ := (MonoidHom.fst A B).comp pR; let δ := (MonoidHom.snd A B).comp pR
  let α' := (MonoidHom.fst A B).comp qL; let β' := (MonoidHom.snd A B).comp qL
  let γ' := (MonoidHom.fst A B).comp qR; let δ' := (MonoidHom.snd A B).comp qR
  have hcomm_ab (a : A) (b : B) : Commute (α a) (γ b) ∧ Commute (β a) (δ b) :=
    have hc : Φ (a, 1) * Φ (1, b) = Φ (1, b) * Φ (a, 1) := by
      rw [← map_mul, ← map_mul]; exact congrArg Φ (Prod.ext (by simp) (by simp))
    ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  have hcomm_ab' (a : A) (b : B) : Commute (α' a) (γ' b) ∧ Commute (β' a) (δ' b) :=
    have hc : Φ.symm (a, 1) * Φ.symm (1, b) = Φ.symm (1, b) * Φ.symm (a, 1) := by
      rw [← map_mul, ← map_mul]; exact congrArg Φ.symm (Prod.ext (by simp) (by simp))
    ⟨congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  have hsplitA (a : A) : a = α (α' a) * γ (β' a) ∧ (1 : B) = β (α' a) * δ (β' a) :=
    have h1 := (Φ.apply_symm_apply (a, 1)).symm.trans (congrArg Φ (Prod.ext (mul_one _).symm
      (one_mul _).symm) |>.trans (map_mul Φ _ _))
    ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hsplitA' (a : A) : a = α' (α a) * γ' (β a) ∧ (1 : B) = β' (α a) * δ' (β a) :=
    have h1 := (Φ.symm_apply_apply (a, 1)).symm.trans (congrArg Φ.symm (Prod.ext (mul_one _).symm
      (one_mul _).symm) |>.trans (map_mul Φ.symm _ _))
    ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hsplitB (b : B) : (1 : A) = α (γ' b) * γ (δ' b) ∧ b = β (γ' b) * δ (δ' b) :=
    have h1 := (Φ.apply_symm_apply (1, b)).symm.trans (congrArg Φ (Prod.ext (mul_one _).symm
      (one_mul _).symm) |>.trans (map_mul Φ _ _))
    ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  have hsplitB' (b : B) : (1 : A) = α' (γ b) * γ' (δ b) ∧ b = β' (γ b) * δ' (δ b) :=
    have h1 := (Φ.symm_apply_apply (1, b)).symm.trans (congrArg Φ.symm (Prod.ext (mul_one _).symm
      (one_mul _).symm) |>.trans (map_mul Φ.symm _ _))
    ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  let fA : Monoid.End A := α.comp α'; let fB : Monoid.End B := δ'.comp δ
  let hA : A →* A := γ.comp β'; let hB : B →* B := β'.comp γ
  have hfA_norm : (fA : A →* A).IsNormalEndo := fun g x ↦ by
    have hga : g = (fA : A →* A) g * hA g := (hsplitA g).1
    have hc : hA g * fA x = fA x * hA g := ((hcomm_ab (α' x) (β' g)).1).eq.symm
    calc fA (g * x * g⁻¹) = fA g * (hA g * fA x) * (hA g)⁻¹ * (fA g)⁻¹ := by
          simp only [map_mul, map_inv, mul_left_inj]; rw [hc]; group
      _ = ((fA : A →* A) g * hA g) * fA x * ((fA : A →* A) g * hA g)⁻¹ := by group
      _ = g * fA x * g⁻¹ := by rw [← hga]
  have hfB_norm : (fB : B →* B).IsNormalEndo := fun g x ↦ by
    have hgb : g = hB g * (fB : B →* B) g := (hsplitB' g).2
    have hc1 : fB g * hB g = hB g * fB g := (hcomm_ab' (γ g) (δ g)).2.eq.symm
    have hc2 : fB x * hB g = hB g * fB x := (hcomm_ab' (γ g) (δ x)).2.eq.symm
    have hc3 : (fB g)⁻¹ * hB g = hB g * (fB g)⁻¹ := ((hcomm_ab' (γ g) (δ g)).2.inv_right).eq.symm
    symm
    calc g * fB x * g⁻¹ = (hB g * (fB : B →* B) g) * fB x * (hB g * (fB : B →* B) g)⁻¹ := by
          rw [← hgb]
      _ = hB g * (fB g * fB x * (fB g)⁻¹) * (hB g)⁻¹ := by group
      _ = (fB g * fB x * (fB g)⁻¹) * hB g * (hB g)⁻¹ := by
          congr 1; simp only [mul_assoc]
          rw [← mul_assoc (hB g) (fB g), ← hc1, mul_assoc (fB g) (hB g),
            ← mul_assoc (hB g) (fB x), ← hc2, mul_assoc (fB x) (hB g), ← hc3]
      _ = fB (g * x * g⁻¹) := by simp [map_mul, map_inv]
  obtain ⟨-, -, hKA_df, -, -, -⟩ := hfA_norm.fitting_decomposition
  obtain ⟨-, -, hKB_df, -, -, -⟩ := hfB_norm.fitting_decomposition
  have hinter_A : β'.comp (fA : A →* A) = (fB : B →* B).comp β' := MonoidHom.ext fun a ↦ by
    simp [fA, fB, eq_inv_of_mul_eq_one_left (hsplitA' (α' a)).2.symm,
      eq_inv_of_mul_eq_one_left (hsplitA a).2.symm, map_inv]
  have hinter_B : γ.comp (fB : B →* B) = (fA : A →* A).comp γ := MonoidHom.ext fun b ↦ by
    simp [fA, fB, eq_inv_of_mul_eq_one_right (hsplitB (δ b)).1.symm,
      eq_inv_of_mul_eq_one_right (hsplitB' b).1.symm, map_inv]
  have hinter_A_pow (m : ℕ) (a : A) : β' ((fA ^ m) a) = (fB ^ m) (β' a) := by
    induction m with | zero => rfl | succ m ih => rw [MonoidHom.end_pow_succ',
      MonoidHom.end_pow_succ', show β' (fA ((fA ^ m) a)) = fB (β' ((fA ^ m) a)) from
        DFunLike.congr_fun hinter_A _, ih]
  have hinter_B_pow (m : ℕ) (b : B) : γ ((fB ^ m) b) = (fA ^ m) (γ b) := by
    induction m with | zero => rfl | succ m ih => rw [MonoidHom.end_pow_succ',
      MonoidHom.end_pow_succ', show γ (fB ((fB ^ m) b)) = fA (γ ((fB ^ m) b)) from
        DFunLike.congr_fun hinter_B _, ih]
  set N := Nat.card A + Nat.card B
  have hKA_eq : (fA ^ N).ker = (fA ^ Nat.card A).ker :=
    hfA_norm.ker_pow_card_add_eq (Nat.card B)
  have hKB_eq : (fB ^ N).ker = (fB ^ Nat.card B).ker := by
    rw [show N = Nat.card B + Nat.card A by omega]; exact hfB_norm.ker_pow_card_add_eq _
  have hhA_inj : ∀ a ∈ (fA ^ N).ker, hA a = 1 → a = 1 := fun a ha ha1 ↦ by
    have hstep : a = fA a := by
      have h1 := (hsplitA a).1; change γ (β' a) = 1 at ha1; rw [ha1, mul_one] at h1; exact h1
    have hfix (t : ℕ) : a = (fA ^ t) a := by
      induction t with | zero => rfl | succ _ ih => rw [MonoidHom.end_pow_succ, ← hstep, ← ih]
    rw [hfix N]; exact ha
  have hhB_inj : ∀ b ∈ (fB ^ N).ker, hB b = 1 → b = 1 := fun b hb hb1 ↦ by
    have hstep : b = fB b := by
      have h1 := (hsplitB' b).2; change β' (γ b) = 1 at hb1; rw [hb1, one_mul] at h1; exact h1
    have hfix (t : ℕ) : b = (fB ^ t) b := by
      induction t with | zero => rfl | succ _ ih => rw [MonoidHom.end_pow_succ, ← hstep, ← ih]
    rw [hfix N]; exact hb
  let βRestr : (fA ^ N).ker →* (fB ^ N).ker :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨β' a, by
        change (fB ^ N) (β' a) = 1; rw [← hinter_A_pow N a, show (fA ^ N) a = 1 from ha, map_one]⟩
      map_one' := Subtype.ext (map_one β'), map_mul' :=
          fun x y ↦ Subtype.ext (map_mul β' x.val y.val) }
  let γRestr : (fB ^ N).ker →* (fA ^ N).ker :=
    { toFun := fun ⟨b, hb⟩ ↦ ⟨γ b, by
        change (fA ^ N) (γ b) = 1; rw [← hinter_B_pow N b, show (fB ^ N) b = 1 from hb, map_one]⟩
      map_one' := Subtype.ext (map_one γ), map_mul' :=
          fun x y ↦ Subtype.ext (map_mul γ x.val y.val) }
  have hβ_inj : Function.Injective βRestr := (MonoidHom.ker_eq_bot_iff βRestr).mp <|
    (Subgroup.eq_bot_iff_forall _).mpr fun ⟨a, ha⟩ hm ↦ Subtype.ext <| hhA_inj a ha <| by
      have h1 : β' a = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hm)
      change γ (β' a) = 1; rw [h1, map_one]
  have hγ_inj : Function.Injective γRestr := (MonoidHom.ker_eq_bot_iff γRestr).mp <|
    (Subgroup.eq_bot_iff_forall _).mpr fun ⟨b, hb⟩ hm ↦ Subtype.ext <| hhB_inj b hb <| by
      have h1 : γ b = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hm)
      change β' (γ b) = 1; rw [h1, map_one]
  have hβ_bij : Function.Bijective βRestr := ⟨hβ_inj, fun y ↦
    let ⟨x, hx⟩ := (Finite.injective_iff_bijective.mp (hγ_inj.comp hβ_inj)).2 (γRestr y)
    ⟨x, hγ_inj hx⟩⟩
  have hKA_bot := hKA_eq ▸ hNC _ _ (hKA_eq ▸ hKA_df) (hKB_eq ▸ hKB_df)
    ⟨MulEquiv.ofBijective βRestr hβ_bij⟩
  have hKB_bot := hKB_eq ▸ hNC.eq_bot_right (hKA_eq ▸ hKA_df) (hKB_eq ▸ hKB_df)
    ⟨MulEquiv.ofBijective βRestr hβ_bij⟩
  have hfA_inj : Function.Injective (fA : A →* A) := (MonoidHom.ker_eq_bot_iff _).mp <|
    le_bot_iff.mp fun x hx ↦ hKA_bot ▸ (by cases hN : Nat.card A with
      | zero => exact absurd hN Nat.card_pos.ne' | succ n' =>
        change (fA ^ (n' + 1)) x = 1; rw [MonoidHom.end_pow_succ, show fA x = 1 from hx, map_one])
  have hfB_inj : Function.Injective (fB : B →* B) := (MonoidHom.ker_eq_bot_iff _).mp <|
    le_bot_iff.mp fun x hx ↦ hKB_bot ▸ (by cases hN : Nat.card B with
      | zero => exact absurd hN Nat.card_pos.ne' | succ n' =>
        change (fB ^ (n' + 1)) x = 1; rw [MonoidHom.end_pow_succ, show fB x = 1 from hx, map_one])
  have hα_bij := Finite.surjective_iff_bijective.mp
    ((Finite.injective_iff_bijective.mp hfA_inj).2.of_comp (f := ⇑α) (g := ⇑α'))
  have hδ_bij := Finite.injective_iff_bijective.mp (hfB_inj.of_comp (f := ⇑δ') (g := ⇑δ))
  refine ⟨hα_bij, hδ_bij, fun a ↦ Subgroup.mem_center_iff.mpr fun b ↦ ?_,
    fun b ↦ Subgroup.mem_center_iff.mpr fun a ↦ ?_⟩
  · obtain ⟨b₀, rfl⟩ := hδ_bij.2 b; exact ((hcomm_ab a b₀).2).eq.symm
  · obtain ⟨a₀, rfl⟩ := hα_bij.2 a; exact ((hcomm_ab a₀ b).1).eq
/-- First diagonal component `a ↦ (Φ (a, 1)).1` is bijective under `HasNoCommonDirectFactor`. -/
theorem bijective_fst_inl_of_hasNoCommonDirectFactor (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) : Function.Bijective (fun a : A ↦ (Φ (a, 1)).1) := (bidwell_core hNC Φ).1
/-- Second diagonal component `b ↦ (Φ (1, b)).2` is bijective under `HasNoCommonDirectFactor`. -/
theorem bijective_snd_inr_of_hasNoCommonDirectFactor (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) : Function.Bijective (fun b : B ↦ (Φ (1, b)).2) := (bidwell_core hNC Φ).2.1
/-- Lower-left component `(Φ (a, 1)).2` lies in `Subgroup.center B`. -/
theorem snd_inl_mem_center_of_hasNoCommonDirectFactor (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) (a : A) : (Φ (a, 1)).2 ∈ Subgroup.center B := (bidwell_core hNC Φ).2.2.1 a
/-- Upper-right component `(Φ (1, b)).1` lies in `Subgroup.center A`. -/
theorem fst_inr_mem_center_of_hasNoCommonDirectFactor (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) (b : B) : (Φ (1, b)).1 ∈ Subgroup.center A := (bidwell_core hNC Φ).2.2.2 b
/-- Bundled automorphism of `A` induced on the first factor by `Φ : MulAut (A × B)`. -/
@[expose] noncomputable def prodFstAut (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) : MulAut A := MulEquiv.ofBijective ((MonoidHom.fst A B).comp
  (Φ.toMonoidHom.comp (MonoidHom.inl A B))) (bijective_fst_inl_of_hasNoCommonDirectFactor hNC Φ)
/-- Definitional unfolding of `MulAut.prodFstAut`. -/
theorem prodFstAut_def (hNC : Group.HasNoCommonDirectFactor A B) (Φ : MulAut (A × B)) :
    prodFstAut hNC Φ = MulEquiv.ofBijective ((MonoidHom.fst A B).comp (Φ.toMonoidHom.comp
      (MonoidHom.inl A B))) (bijective_fst_inl_of_hasNoCommonDirectFactor hNC Φ) := rfl
/-- Evaluation of `MulAut.prodFstAut`. -/
@[simp, grind =] theorem prodFstAut_apply (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) (a : A) : prodFstAut hNC Φ a = (Φ (a, 1)).1 := rfl
/-- Bundled automorphism of `B` induced on the second factor by `Φ : MulAut (A × B)`. -/
@[expose] noncomputable def prodSndAut (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) : MulAut B := MulEquiv.ofBijective ((MonoidHom.snd A B).comp
  (Φ.toMonoidHom.comp (MonoidHom.inr A B))) (bijective_snd_inr_of_hasNoCommonDirectFactor hNC Φ)
/-- Definitional unfolding of `MulAut.prodSndAut`. -/
theorem prodSndAut_def (hNC : Group.HasNoCommonDirectFactor A B) (Φ : MulAut (A × B)) :
    prodSndAut hNC Φ = MulEquiv.ofBijective ((MonoidHom.snd A B).comp (Φ.toMonoidHom.comp
      (MonoidHom.inr A B))) (bijective_snd_inr_of_hasNoCommonDirectFactor hNC Φ) := rfl
/-- Evaluation of `MulAut.prodSndAut`. -/
@[simp, grind =] theorem prodSndAut_apply (hNC : Group.HasNoCommonDirectFactor A B)
    (Φ : MulAut (A × B)) (b : B) : prodSndAut hNC Φ b = (Φ (1, b)).2 := rfl
end BidwellCurranMcCaughan
end MulAut
/-! ### 7. Concrete Positive, Negative, and Sharpness Witnesses -/
section Witnesses
/-- In `DihedralGroup 4` (order `8`), `centralAutSubgroup = innerAut`. -/
theorem MulAut.centralAutSubgroup_dihedralGroup_four_eq_innerAut :
    MulAut.centralAutSubgroup (DihedralGroup 4) = MulAut.innerAut (DihedralGroup 4) :=
  let hE := isExtraspecialPGroup_two_dihedralGroup_four
  MulAut.centralAutSubgroup_eq_innerAut_of_center_eq_commutator_of_isCyclic
    (isExtraspecialPGroup_iff.mp hE).2.2.1.symm hE.isCyclic_center
/-- In `Multiplicative (ZMod 2)`, `centralAutSubgroup = innerAut`, witnessing sharpness of
`¬ IsMulCommutative G ∨ p ≠ 2`. -/
theorem MulAut.centralAutSubgroup_multiplicative_zmod_two_eq_innerAut :
    MulAut.centralAutSubgroup (Multiplicative (ZMod 2)) =
      MulAut.innerAut (Multiplicative (ZMod 2)) := by
  have h01 : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have : Subsingleton (MulAut (Multiplicative (ZMod 2))) := ⟨fun φ ψ ↦ MulEquiv.ext fun x ↦ by
    rcases h01 x with rfl | rfl; · simp
    · have hv (σ : MulAut (Multiplicative (ZMod 2))) : σ (Multiplicative.ofAdd 1) =
          Multiplicative.ofAdd 1 := (h01 _).resolve_left fun h1 ↦
        absurd (σ.injective (h1.trans (map_one σ).symm)) (by decide); rw [hv φ, hv ψ]⟩
  exact Subsingleton.elim _ _
/-- In `Multiplicative (ZMod 2)`, `center ≠ commutator` (order `2` versus order `1`). -/
theorem Subgroup.center_multiplicative_zmod_two_ne_commutator :
    Subgroup.center (Multiplicative (ZMod 2)) ≠
      _root_.commutator (Multiplicative (ZMod 2)) := fun h ↦ by
  rw [Subgroup.center_eq_top, commutator_eq_bot] at h; exact absurd (Subgroup.mem_bot.mp
    (h ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2)))) (by decide)
/-- `Multiplicative (ZMod 3)` and `Equiv.Perm (Fin 3)` share no common nontrivial direct factor. -/
theorem Group.hasNoCommonDirectFactor_zmod_three_perm_fin_three :
    Group.HasNoCommonDirectFactor (Multiplicative (ZMod 3)) (Equiv.Perm (Fin 3)) := by
  intro H K _ hK ⟨e⟩; obtain ⟨K', hKn, hK'n, hdisj, hsup⟩ := hK
  have hdvd3 : Nat.card K ∣ 3 := by
    rw [(Nat.card_congr e.toEquiv).symm]
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
      Subgroup.card_subgroup_dvd_card H
  have hmul6 : Nat.card K * Nat.card K' = 6 := by
    rw [← Nat.card_prod, Nat.card_congr (Subgroup.prodMulEquivOfNormalDisjoint hdisj hsup).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  rcases Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 3) _ hdvd3 with h1 | h3
  · have : Subsingleton K := (Nat.card_eq_one_iff_unique.mp h1).1
    have : Subsingleton H := e.toEquiv.subsingleton; exact Subgroup.eq_bot_of_subsingleton H
  · exfalso; rw [h3] at hmul6; have hcardK' : Nat.card K' = 2 := by omega
    have hK'Z : K' ≤ Subgroup.center (Equiv.Perm (Fin 3)) := fun x hx ↦
      Subgroup.mem_center_iff.mpr fun g ↦ by
        by_cases hx1 : x = 1; · simp [hx1]
        · have hcases : ∀ y ∈ K', y = 1 ∨ y = x := fun y hy ↦ by
            by_contra hnot; push Not at hnot
            have h3le := Nat.card_le_card_of_injective (fun i : Fin 3 ↦
                (![(1 : K'), ⟨x, hx⟩, ⟨y, hy⟩] i : K')) fun i j hij ↦ by
              fin_cases i <;> fin_cases j <;> simp only [Subtype.ext_iff] at hij <;> first
                | rfl | exact absurd hij hx1 | exact absurd hij.symm hx1
                | exact absurd hij hnot.1 | exact absurd hij.symm hnot.1
                | exact absurd hij hnot.2 | exact absurd hij.symm hnot.2
            simp [hcardK'] at h3le
          rcases hcases _ (hK'n.conj_mem x hx g) with h1 | heq
          · exact absurd (by simpa [mul_assoc] using congrArg (fun u ↦ g⁻¹ * u * g) h1) hx1
          · exact eq_mul_of_mul_inv_eq heq
    have hZbot : Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ (by decide :
        ∀ y : Equiv.Perm (Fin 3), (∀ g, g * y = y * g) → y = 1) x (Subgroup.mem_center_iff.mp hx)
    rw [le_bot_iff.mp (hK'Z.trans hZbot.le), Subgroup.card_bot] at hcardK'; omega
/-- Negative witness: two copies of `Multiplicative (ZMod 2)` share a nontrivial direct factor. -/
theorem Group.not_hasNoCommonDirectFactor_zmod_two :
    ¬ Group.HasNoCommonDirectFactor (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) := fun h ↦
  bot_ne_top (h ⊤ ⊤ (Subgroup.isDirectFactor_top _) (Subgroup.isDirectFactor_top _)
    ⟨MulEquiv.refl _⟩).symm
end Witnesses
