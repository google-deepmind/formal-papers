module

public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.GroupAction.FinRotate
import TauCeti.GroupTheory.GroupAction.Primitive.Basic

/-!
# Primitive and Quasiprimitive Group Actions and the Socle Dichotomy

This module develops the (under standard Lean axioms) permutation-group and socle-structure theory
connecting the
group socle $\mathrm{Soc}(G)$ to primitive and quasiprimitive group actions: semiregular and
regular actions, maximal-stabilizer and normal-transitivity characterizations, centralizer
semiregularity and mutual regularity, direct-power decompositions of finite minimal normal
subgroups, the two-minimal-normal bound and socle dichotomy for faithful quasiprimitive actions,
Galois's affine socle theorem and almost simple criterion, and separating finite permutation-group
witnesses.

## Main declarations

- `MulAction.IsSemiregular`, `MulAction.IsRegular`, `MulAction.IsRegular.orbitEquiv`,
  `MulAction.isRegular_iff_existsUnique_smul`: semiregular and regular actions.
- `MulAction.isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer`,
  `MulAction.isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot`: primitive and faithful
  quasiprimitive characterizations.
- `MulAction.isSemiregular_centralizer_of_isPretransitive`,
  `MulAction.isRegular_of_isPretransitive_of_isMulCommutative`,
  `MulAction.isRegular_of_isPretransitive_of_le_centralizer`: centralizer semiregularity and
  mutual regularity.
- `Subgroup.prodMulEquivSupOfNormal`,
  `Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi`,
  `Subgroup.exists_isSimpleGroup_finPi_of_isMinimalNormal`,
  `Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative`,
  `Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal`: direct-power decompositions.
- `MulAction.centralizer_eq_of_isMinimalNormal_of_ne`, `MulAction.minNormalMulOpEquiv`,
  `MulAction.minNormalMulEquiv`, `MulAction.eq_or_eq_of_isMinimalNormal`,
  `MulAction.prodMulEquivSocle`, `MulAction.exists_socle_mulEquiv_finPi_simple`,
  `MulAction.quasiprimitive_socle_dichotomy`: two-minimal-normal bound and socle dichotomy.
- `MulAction.IsRegular.semidirectProductStabilizerMulEquiv`,
  `MulAction.socleSemidirectStabilizerMulEquiv`, `MulAction.galois_affine_socle_of_isSolvable`,
  `MulAction.isAlmostSimpleSocle_of_isQuasiPreprimitive_of_unique_isMinimalNormal`,
  `MulAction.isAlmostSimple_of_isQuasiPreprimitive_of_unique_isMinimalNormal`: Galois's theorem
  and almost simple criterion.
- `MulAction.affine_socle_witness_perm_fin_three`,
  `MulAction.almostSimple_primitive_witness_alternatingGroup_fin_five`,
  `MulAction.almostSimple_primitive_witness_perm_fin_five`, `MulAction.TwoSided.twoSidedMulAction`,
  `MulAction.twoSidedMulAction_witness_alternatingGroup_fin_five`,
  `MulAction.not_isQuasiPreprimitive_multiplicative_zmod_four`: separating witnesses.

## References

* Marco Castelli, *On commutative set-theoretic solutions of the Pentagon Equation*,
  arXiv:2404.13758 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

/-! ### Semiregular and regular group actions -/

namespace MulAction

section SemiregularAndRegular
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- $G$ acts *semiregularly* (freely) on $\Omega$ if every point stabilizer $G_\omega$ is $\bot$.
-/
def IsSemiregular : Prop := ∀ ω : Ω, stabilizer G ω = ⊥

/-- Definitional equality unfolding `IsSemiregular`. -/
theorem isSemiregular_def : IsSemiregular G Ω = ∀ ω : Ω, stabilizer G ω = ⊥ := rfl

/-- Characterization of `IsSemiregular G Ω` as triviality of every point stabilizer. -/
@[simp, grind =] lemma isSemiregular_iff : IsSemiregular G Ω ↔ ∀ ω : Ω, stabilizer G ω = ⊥ :=
  Iff.rfl

/-- Elementwise characterization of `MulAction.IsSemiregular`: only $1$ fixes any point. -/
theorem isSemiregular_iff_eq_one_of_smul_eq :
    IsSemiregular G Ω ↔ ∀ (g : G) (ω : Ω), g • ω = ω → g = 1 := by
  simp only [isSemiregular_iff, eq_bot_iff, le_iff_mem_imp_mem, mem_stabilizer_iff,
    Subgroup.mem_bot]
  exact ⟨fun h g ω hg ↦ h ω hg, fun h ω g hg ↦ h g ω hg⟩

/-- $G$ acts *regularly* (sharply transitively) on $\Omega$ if $\Omega$ is nonempty and the action
is both pretransitive and semiregular. -/
def IsRegular : Prop := Nonempty Ω ∧ IsPretransitive G Ω ∧ IsSemiregular G Ω

/-- Definitional equality unfolding `IsRegular`. -/
theorem isRegular_def :
    IsRegular G Ω = (Nonempty Ω ∧ IsPretransitive G Ω ∧ IsSemiregular G Ω) := rfl

/-- Characterization of `IsRegular G Ω` as nonemptiness, pretransitivity, and semiregularity. -/
@[simp, grind =] lemma isRegular_iff :
    IsRegular G Ω ↔ Nonempty Ω ∧ IsPretransitive G Ω ∧ IsSemiregular G Ω := Iff.rfl

variable {G Ω}

/-- Any semiregular action on a nonempty type is faithful. -/
theorem IsSemiregular.faithfulSMul [Nonempty Ω] (h : IsSemiregular G Ω) : FaithfulSMul G Ω := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  refine ⟨fun {g₁ g₂} hEq ↦ ?_⟩
  have hfix : (g₂⁻¹ * g₁) • ω = ω := by rw [mul_smul, inv_smul_eq_iff, hEq ω]
  exact (inv_mul_eq_one.mp ((isSemiregular_iff_eq_one_of_smul_eq G Ω).mp h _ ω hfix)).symm

/-- For a semiregular action, the orbit map $g \mapsto g \cdot \omega$ is injective. -/
theorem IsSemiregular.smul_left_injective (h : IsSemiregular G Ω) (ω : Ω) :
    Function.Injective (fun g : G ↦ g • ω) := fun g₁ g₂ hEq ↦ by
  have hfix : (g₂⁻¹ * g₁) • ω = ω := by rw [mul_smul, inv_smul_eq_iff]; exact hEq
  exact (inv_mul_eq_one.mp ((isSemiregular_iff_eq_one_of_smul_eq G Ω).mp h _ ω hfix)).symm

/-- For a semiregular action of $G$ on a nonempty finite set $\Omega$, $|G| \le |\Omega|$. -/
theorem IsSemiregular.natCard_le [Finite Ω] [Nonempty Ω] (h : IsSemiregular G Ω) :
    Nat.card G ≤ Nat.card Ω :=
  let ⟨ω⟩ := ‹Nonempty Ω›
  Nat.card_le_card_of_injective (fun g : G ↦ g • ω) (h.smul_left_injective ω)

/-- Semiregularity passes to smaller subgroups. -/
theorem IsSemiregular.of_le {H K : Subgroup G} (hle : H ≤ K) (hK : IsSemiregular K Ω) :
    IsSemiregular H Ω :=
  (isSemiregular_iff_eq_one_of_smul_eq H Ω).mpr fun ⟨h, hh⟩ ω hfix ↦
    Subtype.ext (congrArg (Subtype.val : K → G)
      ((isSemiregular_iff_eq_one_of_smul_eq K Ω).mp hK ⟨h, hle hh⟩ ω hfix))

/-- Nonemptiness of the carrier under a regular action. -/
theorem IsRegular.nonempty (h : IsRegular G Ω) : Nonempty Ω := h.1

/-- Pretransitivity of a regular action. -/
theorem IsRegular.isPretransitive (h : IsRegular G Ω) : IsPretransitive G Ω := h.2.1

/-- Semiregularity of a regular action. -/
theorem IsRegular.isSemiregular (h : IsRegular G Ω) : IsSemiregular G Ω := h.2.2

/-- Every regular action is faithful. -/
theorem IsRegular.faithfulSMul (h : IsRegular G Ω) : FaithfulSMul G Ω :=
  have := h.nonempty; h.isSemiregular.faithfulSMul

/-- Under a regular action, the orbit map $g \mapsto g \cdot \omega$ is bijective. -/
theorem IsRegular.bijective_smul (h : IsRegular G Ω) (ω : Ω) :
    Function.Bijective (fun g : G ↦ g • ω) :=
  have := h.isPretransitive; ⟨h.isSemiregular.smul_left_injective ω, exists_smul_eq G ω⟩

/-- Canonical basepoint bijection $G \simeq \Omega$ sending $g \mapsto g \cdot \omega$. -/
noncomputable def IsRegular.orbitEquiv (h : IsRegular G Ω) (ω : Ω) : G ≃ Ω :=
  Equiv.ofBijective (fun g : G ↦ g • ω) (h.bijective_smul ω)

/-- Evaluation of `IsRegular.orbitEquiv` at $g \in G$. -/
@[simp, grind =] lemma IsRegular.orbitEquiv_apply (h : IsRegular G Ω) (ω : Ω) (g : G) :
    h.orbitEquiv ω g = g • ω := rfl

/-- Left-inverse property for `IsRegular.orbitEquiv` in $\Omega$. -/
@[simp, grind =] lemma IsRegular.smul_orbitEquiv_symm (h : IsRegular G Ω) (ω x : Ω) :
    (h.orbitEquiv ω).symm x • ω = x := (h.orbitEquiv ω).apply_symm_apply x

/-- Right-inverse property for `IsRegular.orbitEquiv` in $G$. -/
@[simp, grind =] lemma IsRegular.orbitEquiv_symm_smul (h : IsRegular G Ω) (ω : Ω) (g : G) :
    (h.orbitEquiv ω).symm (g • ω) = g := (h.orbitEquiv ω).symm_apply_apply g

/-- If $G$ acts regularly on $\Omega$, then $|G| = |\Omega|$. -/
theorem IsRegular.natCard_eq (h : IsRegular G Ω) : Nat.card G = Nat.card Ω :=
  let ⟨ω⟩ := h.nonempty; Nat.card_congr (h.orbitEquiv ω)

variable (G Ω) in
/-- Sharp-transitivity characterization of `MulAction.IsRegular`. -/
theorem isRegular_iff_existsUnique_smul :
    IsRegular G Ω ↔ Nonempty Ω ∧ ∀ x y : Ω, ∃! g : G, g • x = y := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun x y ↦ (h.bijective_smul x).existsUnique y⟩,
    fun ⟨hne, huniq⟩ ↦ ⟨hne, ⟨fun x y ↦ (huniq x y).exists⟩, ?_⟩⟩
  rw [isSemiregular_iff_eq_one_of_smul_eq]
  exact fun g ω hg ↦ (huniq ω ω).unique hg (one_smul G ω)

end SemiregularAndRegular

/-- The canonical left-translation action of any group $G$ on itself is regular. -/
theorem isRegular_self (G : Type*) [Group G] : IsRegular G G :=
  (isRegular_iff_existsUnique_smul G G).mpr
    ⟨⟨1⟩, fun x y ↦ ⟨y * x⁻¹, inv_mul_cancel_right y x, fun _ hg ↦ eq_mul_inv_of_mul_eq hg⟩⟩

/-! ### Primitive and quasiprimitive characterizations -/

/-- Maximal-stabilizer characterization of primitivity on a nontrivial carrier $\Omega$. -/
theorem isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (G : Type*) {Ω : Type*}
    [Group G] [MulAction G Ω] [Nontrivial Ω] (ω : Ω) :
    IsPreprimitive G Ω ↔ IsPretransitive G Ω ∧ IsCoatom (stabilizer G ω) :=
  ⟨fun h ↦ ⟨h.toIsPretransitive, IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G ω⟩,
    fun ⟨_, hmax⟩ ↦ (isCoatom_stabilizer_iff_preprimitive G ω).mp hmax⟩

/-- Normal-subgroup transitivity characterization of faithful quasiprimitive actions. -/
theorem isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot (G Ω : Type*)
    [Group G] [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] :
    IsQuasiPreprimitive G Ω ↔
      Nontrivial G ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → IsPretransitive N Ω := by
  refine ⟨fun _ ↦ ⟨?_, fun N _ hne ↦
    IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hne⟩, fun ⟨_, hall⟩ ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := ‹Nontrivial Ω›; obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact ⟨⟨g, 1, fun hg ↦ hxy (by rw [hg, one_smul])⟩⟩
  · have htop : IsPretransitive (⊤ : Subgroup G) Ω := hall ⊤ inferInstance top_ne_bot
    exact
      { toIsPretransitive := ⟨fun x y ↦ by
          obtain ⟨⟨g, _⟩, rfl⟩ := @exists_smul_eq _ _ _ htop x y; exact ⟨g, rfl⟩⟩
        isPretransitive_of_normal := fun {N} hN hfix ↦ hall N hN fun hbot ↦ hfix (by
          ext ω; simp only [Set.mem_univ, iff_true, mem_fixedPoints]
          rintro ⟨g, hg⟩; rw [hbot, Subgroup.mem_bot] at hg; rw [Subgroup.mk_smul, hg, one_smul]) }

/-! ### Centralizer semiregularity and mutual regularity -/

section CentralizerRegularity
variable {G Ω : Type*} [Group G] [MulAction G Ω]

private theorem finite_of_isPretransitive [Finite G] [Nonempty Ω] [IsPretransitive G Ω] :
    Finite Ω :=
  let ⟨ω⟩ := ‹Nonempty Ω›; Finite.of_surjective (fun g : G ↦ g • ω) (exists_smul_eq G ω)

private theorem natCard_le_of_isPretransitive [Finite G] [Nonempty Ω] [IsPretransitive G Ω] :
    Nat.card Ω ≤ Nat.card G :=
  let ⟨ω⟩ := ‹Nonempty Ω›; Nat.card_le_card_of_surjective (fun g : G ↦ g • ω) (exists_smul_eq G ω)

/-- **Centralizer semiregularity**: if $G$ acts faithfully on $\Omega$ and $M \le G$ acts
pretransitively, then $C_G(M)$ acts semiregularly on $\Omega$. -/
theorem isSemiregular_centralizer_of_isPretransitive [FaithfulSMul G Ω] {M : Subgroup G}
    [IsPretransitive M Ω] : IsSemiregular (Subgroup.centralizer (M : Set G)) Ω := by
  refine (isSemiregular_iff_eq_one_of_smul_eq _ Ω).mpr fun ⟨c, hc⟩ ω hfix ↦
    Subtype.ext (eq_of_smul_eq_smul (α := Ω) fun α ↦ ?_)
  obtain ⟨⟨m, hm⟩, rfl⟩ := exists_smul_eq M ω α
  have hmc : m * c = c * m := Subgroup.mem_centralizer_iff.mp hc m hm
  change c • (m • ω) = (1 : G) • (m • ω)
  rw [← mul_smul, ← hmc, mul_smul, show c • ω = ω from hfix, one_smul]

/-- Any subgroup $N \le C_G(M)$ centralizing a pretransitive subgroup $M$ acts semiregularly. -/
theorem isSemiregular_of_le_centralizer_of_isPretransitive [FaithfulSMul G Ω] {M N : Subgroup G}
    [IsPretransitive M Ω] (hle : N ≤ Subgroup.centralizer (M : Set G)) : IsSemiregular N Ω :=
  (isSemiregular_centralizer_of_isPretransitive (M := M)).of_le hle

/-- Every faithful pretransitive action of an abelian group on a nonempty set is regular. -/
theorem isRegular_of_isPretransitive_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω]
    [IsPretransitive G Ω] [IsMulCommutative G] : IsRegular G Ω := by
  refine ⟨inferInstance, inferInstance, (isSemiregular_iff_eq_one_of_smul_eq G Ω).mpr
    fun g ω hfix ↦ eq_of_smul_eq_smul (α := Ω) fun α ↦ ?_⟩
  obtain ⟨m, rfl⟩ := exists_smul_eq G ω α; rw [← mul_smul, mul_comm', mul_smul, hfix, one_smul]

/-- **Mutual regularity**: commuting pretransitive subgroups $M, N \le G$ ($N \le C_G(M)$) in a
faithful action on nonempty $\Omega$ both act regularly. -/
theorem isRegular_of_isPretransitive_of_le_centralizer [FaithfulSMul G Ω] [Nonempty Ω]
    {M N : Subgroup G} [IsPretransitive M Ω] [IsPretransitive N Ω]
    (hle : N ≤ Subgroup.centralizer (M : Set G)) : IsRegular M Ω ∧ IsRegular N Ω := by
  have hle' : M ≤ Subgroup.centralizer (N : Set G) := fun m hm ↦
    Subgroup.mem_centralizer_iff.mpr fun n hn ↦ (Subgroup.mem_centralizer_iff.mp (hle hn) m hm).symm
  exact ⟨⟨inferInstance, inferInstance, isSemiregular_of_le_centralizer_of_isPretransitive hle'⟩,
    ⟨inferInstance, inferInstance, isSemiregular_of_le_centralizer_of_isPretransitive hle⟩⟩

/-- For commuting pretransitive subgroups $M, N \le G$ on nonempty $\Omega$,
$|M| = |\Omega|$ and $|N| = |\Omega|$. -/
theorem natCard_eq_of_isPretransitive_of_le_centralizer [FaithfulSMul G Ω] [Nonempty Ω]
    {M N : Subgroup G} [IsPretransitive M Ω] [IsPretransitive N Ω]
    (hle : N ≤ Subgroup.centralizer (M : Set G)) :
    Nat.card M = Nat.card Ω ∧ Nat.card N = Nat.card Ω :=
  let ⟨hM, hN⟩ := isRegular_of_isPretransitive_of_le_centralizer hle; ⟨hM.natCard_eq, hN.natCard_eq⟩

end CentralizerRegularity

/-- In a faithful action of finite $G$ on nonempty $\Omega$, any pretransitive $N \le C_G(M)$
commuting with pretransitive $M \le G$ equals $C_G(M)$. -/
theorem eq_centralizer_of_isPretransitive_of_le_centralizer {G : Type*} (Ω : Type*) [Group G]
    [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    [IsPretransitive M Ω] [IsPretransitive N Ω] (hle : N ≤ Subgroup.centralizer (M : Set G)) :
    N = Subgroup.centralizer (M : Set G) := by
  have : Finite Ω := finite_of_isPretransitive (G := N)
  exact Subgroup.eq_of_le_of_card_ge hle
    ((isSemiregular_centralizer_of_isPretransitive (M := M)).natCard_le.trans
      (natCard_le_of_isPretransitive (G := N) (Ω := Ω)))

/-- Positive witness: $\langle \mathrm{finRotate}(5) \rangle$ acts regularly on $\mathrm{Fin}(5)$.
-/
theorem isRegular_zpowers_finRotate_five : IsRegular (Subgroup.zpowers (finRotate 5)) (Fin 5) :=
  have : IsPretransitive (Subgroup.zpowers (finRotate 5)) (Fin 5) :=
    TauCeti.isPretransitive_of_finRotate_mem (Subgroup.mem_zpowers (finRotate 5))
  isRegular_of_isPretransitive_of_isMulCommutative

/-- Positive witness for `MulAction.IsSemiregular` on a nontrivial carrier. -/
theorem isSemiregular_zpowers_finRotate_five :
    IsSemiregular (Subgroup.zpowers (finRotate 5)) (Fin 5) :=
  isRegular_zpowers_finRotate_five.isSemiregular

/-- Negative witness: $\mathrm{Perm}(\mathrm{Fin}(3))$ does not act semiregularly on
$\mathrm{Fin}(3)$. -/
theorem not_isSemiregular_perm_fin_three : ¬ IsSemiregular (Equiv.Perm (Fin 3)) (Fin 3) := by
  rw [isSemiregular_iff_eq_one_of_smul_eq]; push Not
  exact ⟨Equiv.swap 1 2, 0, by decide, by decide⟩

/-- Negative witness: $\mathrm{Perm}(\mathrm{Fin}(3))$ does not act regularly on $\mathrm{Fin}(3)$.
-/
theorem not_isRegular_perm_fin_three : ¬ IsRegular (Equiv.Perm (Fin 3)) (Fin 3) :=
  fun h ↦ not_isSemiregular_perm_fin_three h.isSemiregular

end MulAction

/-! ### Direct-power decomposition of minimal normal subgroups in finite groups -/

section MinimalNormalDirectPower

/-- Canonical internal direct-product isomorphism $M \times N \simeq^* M \sqcup N$ for normal
subgroups $M, N \trianglelefteq G$ with $M \sqcap N = \bot$. -/
noncomputable def Subgroup.prodMulEquivSupOfNormal {G : Type*} [Group G] {M N : Subgroup G}
    [M.Normal] [N.Normal] (hinf : M ⊓ N = ⊥) : (M × N) ≃* ↥(M ⊔ N) := by
  have hcomm : ∀ {m n : G}, m ∈ M → n ∈ N → m * n = n * m := fun {m n} hm hn ↦
    commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
      (le_bot_iff.mp <| hinf ▸ le_inf (Subgroup.commutator_le_left M N)
        (Subgroup.commutator_le_right M N)) ▸ Subgroup.commutator_mem_commutator hm hn
  let f : (M × N) →* ↥(M ⊔ N) :=
    { toFun := fun p ↦ ⟨p.1 * p.2, Subgroup.mul_mem_sup p.1.property p.2.property⟩
      map_one' := Subtype.ext (mul_one 1)
      map_mul' := fun p q ↦ Subtype.ext <| by
        change (p.1 : G) * (q.1 : G) * ((p.2 : G) * (q.2 : G)) =
          (p.1 : G) * (p.2 : G) * ((q.1 : G) * (q.2 : G))
        rw [mul_assoc (p.1 : G), ← mul_assoc (q.1 : G), hcomm q.1.property p.2.property,
          mul_assoc (p.2 : G), ← mul_assoc (p.1 : G)] }
  refine MulEquiv.ofBijective f ⟨fun p q hEq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hmul : (p.1 : G) * (p.2 : G) = (q.1 : G) * (q.2 : G) := congrArg Subtype.val hEq
    have hmem : (q.1 : G)⁻¹ * (p.1 : G) = (q.2 : G) * (p.2 : G)⁻¹ := by
      calc (q.1 : G)⁻¹ * (p.1 : G) = (q.1 : G)⁻¹ * ((p.1 : G) * (p.2 : G)) * (p.2 : G)⁻¹ := by
              simp [mul_assoc]
        _ = (q.2 : G) * (p.2 : G)⁻¹ := by rw [hmul]; simp
    have hbot : (q.1 : G)⁻¹ * (p.1 : G) ∈ M ⊓ N :=
      ⟨M.mul_mem (M.inv_mem q.1.property) p.1.property,
        hmem ▸ N.mul_mem q.2.property (N.inv_mem p.2.property)⟩
    rw [hinf, Subgroup.mem_bot] at hbot
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp hbot).symm)
      (Subtype.ext (mul_inv_eq_one.mp (hmem.symm.trans hbot)).symm)
  · change x ∈ ((M ⊔ N : Subgroup G) : Set G) at hx; rw [Subgroup.mul_normal M N] at hx
    obtain ⟨m, hm, n, hn, rfl⟩ := hx; exact ⟨(⟨m, hm⟩, ⟨n, hn⟩), rfl⟩

/-- Coercion to $G$ of `Subgroup.prodMulEquivSupOfNormal hinf p` as $(p.1 : G) * (p.2 : G)$. -/
@[simp, grind =] lemma Subgroup.prodMulEquivSupOfNormal_apply {G : Type*} [Group G]
    {M N : Subgroup G} [M.Normal] [N.Normal] (hinf : M ⊓ N = ⊥) (p : M × N) :
    (Subgroup.prodMulEquivSupOfNormal hinf p : G) = (p.1 : G) * (p.2 : G) := rfl

private def piSnocMulEquiv {T : Type*} [Group T] (k : ℕ) :
    ((Fin k → T) × T) ≃* (Fin (k + 1) → T) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last k))
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv f := Fin.snoc_init_self f
  map_mul' _ _ := funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i

private lemma sSup_autMap_eq_top {N : Type*} [Group N] [hN : Group.IsCharacteristicallySimple N]
    {T : Subgroup N} (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    sSup {K : Subgroup N | ∃ φ : MulAut N, K = T.map (φ : N →* N)} = ⊤ := by
  let J : Subgroup N := sSup {K : Subgroup N | ∃ φ : MulAut N, K = T.map (φ : N →* N)}
  have hJ_char : J.Characteristic := Subgroup.characteristic_iff_map_le.mpr fun ψ ↦ by
    rw [Subgroup.map_le_iff_le_comap]; refine sSup_le ?_; rintro _ ⟨φ, rfl⟩
    rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_map]; exact le_sSup ⟨φ.trans ψ, rfl⟩
  have hJ_ne : J ≠ ⊥ := ne_bot_of_le_ne_bot hT.ne_bot <|
    (by simp : T = T.map (MulEquiv.refl N : N →* N)) ▸ le_sSup ⟨MulEquiv.refl N, rfl⟩
  exact (hN.eq_bot_or_eq_top_of_characteristic J hJ_char).resolve_left hJ_ne

private lemma isSimpleGroup_of_minimalNormal_of_isCharSimple {N : Type*} [Group N]
    [Group.IsCharacteristicallySimple N] {T : Subgroup N}
    (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    IsSimpleGroup T := by
  have := hT.normal; have : Nontrivial T := (Subgroup.nontrivial_iff_ne_bot T).mpr hT.ne_bot
  let S : Set (Subgroup N) := {K : Subgroup N | PaperLib.Subgroup.IsMinimalNormal K ∧ K ≠ T}
  let M : Subgroup N := sSup S
  have hM_cent : M ≤ Subgroup.centralizer (T : Set N) :=
    sSup_le fun K ⟨hK, hne⟩ ↦ hT.le_centralizer_of_ne hK hne.symm
  have hTM_top : T ⊔ M = ⊤ := by
    rw [← top_le_iff, ← sSup_autMap_eq_top hT]; refine sSup_le ?_; rintro _ ⟨φ, rfl⟩
    rcases eq_or_ne (T.map (φ : N →* N)) T with heq | hne
    · exact heq.le.trans le_sup_left
    · exact (le_sSup (s := S) ⟨hT.map_mulEquiv φ, hne⟩).trans le_sup_right
  refine ⟨fun A hA ↦ ?_⟩
  let A' : Subgroup N := A.map T.subtype; have hA'_le : A' ≤ T := Subgroup.map_subtype_le A
  have hconj : ∀ {g : N}, (∀ x ∈ A', g * x * g⁻¹ ∈ A') →
      (∀ x ∈ A', g⁻¹ * x * (g⁻¹)⁻¹ ∈ A') → g ∈ Subgroup.normalizer (A' : Set N) :=
    fun {g} h₁ h₂ ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦
      ⟨fun hx ↦ h₁ x hx, fun hx ↦ by simpa [mul_assoc] using h₂ (g * x * g⁻¹) hx⟩
  have hT_norm : T ≤ Subgroup.normalizer (A' : Set N) := by
    have hs : ∀ t ∈ T, ∀ x ∈ A', t * x * t⁻¹ ∈ A' := by
      rintro t ht _ ⟨a, ha, rfl⟩; exact ⟨⟨t, ht⟩ * a * ⟨t, ht⟩⁻¹, hA.conj_mem a ha ⟨t, ht⟩, rfl⟩
    exact fun t ht ↦ hconj (hs t ht) (hs t⁻¹ (inv_mem ht))
  have hM_norm : M ≤ Subgroup.normalizer (A' : Set N) := by
    have hs : ∀ m ∈ M, ∀ x ∈ A', m * x * m⁻¹ ∈ A' := fun m hm x hx ↦ by
      rwa [← Subgroup.mem_centralizer_iff.mp (hM_cent hm) x (hA'_le hx), mul_inv_cancel_right]
    exact fun m hm ↦ hconj (hs m hm) (hs m⁻¹ (inv_mem hm))
  have hA'_norm : A'.Normal :=
    Subgroup.normalizer_eq_top_iff.mp (top_unique (hTM_top ▸ sup_le hT_norm hM_norm))
  rcases hT.eq_bot_or_eq_self hA'_norm hA'_le with hbot | hself
  · exact Or.inl (Subgroup.map_subtype_inj.mp (hbot.trans (Subgroup.map_bot T.subtype).symm))
  · exact Or.inr (Subgroup.map_subtype_inj.mp
      (hself.trans (by rw [Subgroup.map_top, Subgroup.range_subtype])))

private lemma exists_finPi_of_isCharSimple_aux {N : Type*} [Group N] [Finite N]
    [Group.IsCharacteristicallySimple N] {T : Subgroup N}
    (hT : PaperLib.Subgroup.IsMinimalNormal T) :
    ∀ n : ℕ, ∀ (R : Subgroup N) (_ : R.Normal) (k : ℕ), 1 ≤ k →
      Nonempty (R ≃* (Fin k → T)) → Nat.card N - Nat.card R ≤ n →
      ∃ s : ℕ, 1 ≤ s ∧ Nonempty (N ≃* (Fin s → T)) := by
  intro n; induction n with
  | zero =>
    intro R _ k hk ⟨eR⟩ hle
    have htop : R = ⊤ := Subgroup.eq_top_of_card_eq R (le_antisymm
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) (by omega))
    exact ⟨k, hk, ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr htop.symm)).trans eR⟩⟩
  | succ n ih =>
    intro R hRn k hk ⟨eR⟩ hle
    by_cases hRtop : R = ⊤
    · exact ⟨k, hk, ⟨(Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hRtop.symm)).trans eR⟩⟩
    · have hex : ∃ φ : MulAut N, ¬ T.map (φ : N →* N) ≤ R := by
        by_contra hall; push Not at hall
        exact hRtop (top_unique <| by
          rw [← sSup_autMap_eq_top hT]; exact sSup_le (by rintro _ ⟨φ, rfl⟩; exact hall φ))
      obtain ⟨φ, hnotle⟩ := hex; let K : Subgroup N := T.map (φ : N →* N)
      have hK : PaperLib.Subgroup.IsMinimalNormal K := hT.map_mulEquiv φ; have := hK.normal
      have hinf : R ⊓ K = ⊥ :=
        (hK.eq_bot_or_eq_self (Subgroup.normal_inf_normal R K) inf_le_right).resolve_right
          fun hEq ↦ hnotle (inf_eq_right.mp hEq)
      let eRK : ↥(R ⊔ K) ≃* (Fin (k + 1) → T) :=
        ((Subgroup.prodMulEquivSupOfNormal hinf).symm.trans
          (MulEquiv.prodCongr eR (φ.subgroupMap T).symm)).trans (piSnocMulEquiv k)
      have hlt : Nat.card R < Nat.card ↥(R ⊔ K) := by
        rw [← Nat.card_congr (Subgroup.prodMulEquivSupOfNormal hinf).toEquiv, Nat.card_prod]
        have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK.ne_bot
        exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
      exact ih (R ⊔ K) (Subgroup.sup_normal R K) (k + 1) (by omega) ⟨eRK⟩ (by omega)

/-- Every finite characteristically simple group $N$ is isomorphic to $\mathrm{Fin}(s) \to T$
($s \ge 1$) for a simple subgroup $T \le N$. -/
theorem Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi {N : Type*} [Group N]
    [Finite N] [Group.IsCharacteristicallySimple N] :
    ∃ (s : ℕ) (T : Subgroup N), 1 ≤ s ∧ IsSimpleGroup T ∧ Nonempty (N ≃* (Fin s → T)) := by
  obtain ⟨T, hT, _⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := N)
    (K := ⊤) top_ne_bot
  let e1 : T ≃* (Fin 1 → T) :=
    { toFun := fun x _ ↦ x, invFun := fun f ↦ f 0, left_inv := fun _ ↦ rfl,
      right_inv := fun f ↦ funext fun i ↦ Subsingleton.elim 0 i ▸ rfl, map_mul' := fun _ _ ↦ rfl }
  obtain ⟨s, hs, ⟨eN⟩⟩ :=
    exists_finPi_of_isCharSimple_aux hT (Nat.card N) T hT.normal 1 le_rfl ⟨e1⟩ (Nat.sub_le _ _)
  exact ⟨s, T, hs, isSimpleGroup_of_minimalNormal_of_isCharSimple hT, ⟨eN⟩⟩

namespace Subgroup

/-- Every minimal normal subgroup $N$ of a finite group $G$ is isomorphic to $\mathrm{Fin}(s) \to
T$ ($s \ge 1$) for a simple subgroup $T \le G$. -/
theorem exists_isSimpleGroup_finPi_of_isMinimalNormal {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    ∃ (s : ℕ) (T : Subgroup G), 1 ≤ s ∧ IsSimpleGroup T ∧ Nonempty (N ≃* (Fin s → T)) := by
  have := hN.isCharacteristicallySimple
  obtain ⟨s, T₀, hs, hSimp, ⟨eN⟩⟩ :=
    Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi (N := N)
  let T : Subgroup G := T₀.map N.subtype
  let eT : T₀ ≃* T := T₀.equivMapOfInjective N.subtype N.subtype_injective
  exact ⟨s, T, hs, eT.symm.isSimpleGroup, ⟨eN.trans (MulEquiv.piCongrRight fun _ ↦ eT)⟩⟩

/-- Every abelian minimal normal subgroup $N$ of a finite group $G$ is isomorphic to
$\mathrm{Fin}(d) \to \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ ($p$ prime, $d \ge 1$). -/
theorem exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative {G : Type*} [Group G]
    [Finite G] {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) [IsMulCommutative N] :
    ∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧ Nonempty (N ≃* (Fin d → Multiplicative (ZMod p))) := by
  obtain ⟨d, T, hd, hSimp, ⟨eN⟩⟩ := exists_isSimpleGroup_finPi_of_isMinimalNormal hN
  have : NeZero d := ⟨by omega⟩
  have hCommT : IsMulCommutative T := .of_comm fun a b ↦ by
    have hEq := mul_comm' (eN.symm (fun _ ↦ a)) (eN.symm (fun _ ↦ b))
    simpa only [map_mul, MulEquiv.apply_symm_apply, Pi.mul_apply] using congrFun (congrArg eN hEq) 0
  obtain ⟨p, hp, ⟨eT⟩⟩ :=
    (Group.isPrimeCyclicSimple_iff_isSimpleGroup_and_isMulCommutative (G := T)).mpr ⟨hSimp, hCommT⟩
  exact ⟨p, d, hp, hd, ⟨eN.trans (MulEquiv.piCongrRight fun _ ↦ eT)⟩⟩

/-- Every nonabelian minimal normal subgroup $N$ of a finite group $G$ is isomorphic to
$\mathrm{Fin}(s) \to T$ ($s \ge 1$) for a nonabelian simple subgroup $T \le G$. -/
theorem exists_isNonabelianSimple_finPi_of_isMinimalNormal {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) (hNotComm : ¬ IsMulCommutative N) :
    ∃ (s : ℕ) (T : Subgroup G), 1 ≤ s ∧ Group.IsNonabelianSimple T ∧
      Nonempty (N ≃* (Fin s → T)) := by
  obtain ⟨s, T, hs, hSimp, ⟨eN⟩⟩ := exists_isSimpleGroup_finPi_of_isMinimalNormal hN
  refine ⟨s, T, hs, ⟨fun hComm ↦ hNotComm (.of_comm fun x y ↦ eN.injective <| funext fun i ↦ ?_)⟩,
    ⟨eN⟩⟩
  simp only [map_mul, Pi.mul_apply]; exact mul_comm' (eN x i) (eN y i)

end Subgroup

end MinimalNormalDirectPower

/-! ### Quasiprimitive two-minimal-normal bound and socle dichotomy -/

namespace MulAction

section QuasiprimitiveSocle

private lemma isMinimalNormal_to_paperLib {G : Type*} [Group G] {N : Subgroup G}
    (h : N.IsMinimalNormal) : PaperLib.Subgroup.IsMinimalNormal N :=
  ⟨h.normal, h.ne_bot, fun _ hnorm hle ↦ h.eq_bot_or_eq hnorm hle⟩

private theorem nontrivial_of_isPretransitive_of_nontrivial {G : Type*} (Ω : Type*) [Group G]
    [MulAction G Ω] [Nontrivial Ω] [IsPretransitive G Ω] : Nontrivial G := by
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial Ω›; obtain ⟨g, rfl⟩ := exists_smul_eq G x y
  exact ⟨⟨g, 1, fun hg ↦ hxy (by rw [hg, one_smul])⟩⟩

/-- The socle of any finite group acting quasiprimitively on nontrivial $\Omega$ is nontrivial. -/
theorem socle_ne_bot_of_isQuasiPreprimitive {G : Type*} (Ω : Type*) [Group G] [Finite G]
    [MulAction G Ω] [Nontrivial Ω] [IsQuasiPreprimitive G Ω] : Subgroup.socle G ≠ ⊥ :=
  have := nontrivial_of_isPretransitive_of_nontrivial (G := G) Ω
  Subgroup.socle_ne_bot_of_finite

section GeneralQuasiprimitive
variable {G Ω : Type*} [Group G] [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω]
  [IsQuasiPreprimitive G Ω]

/-- In a faithful quasiprimitive action, every nontrivial abelian normal subgroup acts regularly.
-/
theorem isRegular_of_isQuasiPreprimitive_of_isMulCommutative {N : Subgroup G} (hN : N.Normal)
    (hne : N ≠ ⊥) [IsMulCommutative N] : IsRegular N Ω :=
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hne
  isRegular_of_isPretransitive_of_isMulCommutative

/-- Distinct minimal normal subgroups $M \neq N$ in a faithful quasiprimitive action act regularly.
-/
theorem isRegular_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : IsRegular M Ω :=
  have := hM.normal; have := hN.normal
  have : IsPretransitive M Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot M hM.ne_bot
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN.ne_bot
  (isRegular_of_isPretransitive_of_le_centralizer (hM.le_centralizer_of_ne hN hne)).1

/-- For distinct minimal normal subgroups $M \neq N$, $|M| = |\Omega|$. -/
theorem natCard_eq_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : Nat.card M = Nat.card Ω :=
  (isRegular_of_isMinimalNormal_of_ne hM hN hne).natCard_eq

/-- Canonical basepoint opposite isomorphism $N \simeq^* M^{\mathrm{op}}$ at $\omega \in \Omega$
between distinct minimal normal subgroups $M \neq N$. -/
noncomputable def minNormalMulOpEquiv {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) (ω : Ω) : N ≃* Mᵐᵒᵖ := by
  have hMreg := isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hM hN hne
  have hNreg := isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hN hM hne.symm
  let e : N ≃ Mᵐᵒᵖ := ((hNreg.orbitEquiv ω).trans (hMreg.orbitEquiv ω).symm).trans
    MulOpposite.opEquiv
  refine { e with map_mul' := fun n₁ n₂ ↦ MulOpposite.unop_injective <|
    hMreg.isSemiregular.smul_left_injective ω ?_ }
  let m₁ : M := (hMreg.orbitEquiv ω).symm (n₁ • ω)
  let m₂ : M := (hMreg.orbitEquiv ω).symm (n₂ • ω)
  have hm₁ : (m₁ : G) • ω = (n₁ : G) • ω := hMreg.smul_orbitEquiv_symm ω (n₁ • ω)
  have hm₂ : (m₂ : G) • ω = (n₂ : G) • ω := hMreg.smul_orbitEquiv_symm ω (n₂ • ω)
  have hcomm : (m₂ : G) * (n₁ : G) = (n₁ : G) * (m₂ : G) :=
    Subgroup.mem_centralizer_iff.mp
      (hM.le_centralizer_of_ne hN hne n₁.property) m₂.val m₂.property
  refine (hMreg.smul_orbitEquiv_symm ω ((n₁ * n₂) • ω)).trans ?_
  calc ((n₁ : G) * (n₂ : G)) • ω = ((n₁ : G) * (m₂ : G)) • ω := by rw [mul_smul, ← hm₂, ← mul_smul]
    _ = (m₂ : G) • ((n₁ : G) • ω) := by rw [← hcomm, mul_smul]
    _ = ((e n₁ * e n₂).unop : M) • ω := by rw [← hm₁, ← mul_smul]; rfl

/-- Orbit-matching relation for `minNormalMulOpEquiv`. -/
@[simp, grind =] lemma smul_unop_minNormalMulOpEquiv {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) (ω : Ω) (n : N) :
    ((minNormalMulOpEquiv hM hN hne ω n).unop : G) • ω = (n : G) • ω :=
  (isRegular_of_isMinimalNormal_of_ne hM hN hne).smul_orbitEquiv_symm ω (n • ω)

/-- Canonical basepoint isomorphism $\psi \colon M \simeq^* N$ characterized by
$\psi(m)^{-1} \cdot \omega = m \cdot \omega$. -/
noncomputable def minNormalMulEquiv {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) (ω : Ω) : M ≃* N :=
  (minNormalMulOpEquiv hN hM hne.symm ω).trans (MulEquiv.inv' N).symm

/-- Basepoint relation $\psi(m)^{-1} \cdot \omega = m \cdot \omega$ for `minNormalMulEquiv`. -/
@[simp, grind =] lemma inv_minNormalMulEquiv_smul {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) (ω : Ω) (m : M) :
    (minNormalMulEquiv hM hN hne ω m : G)⁻¹ • ω = (m : G) • ω := by
  simp only [minNormalMulEquiv, MulEquiv.trans_apply, MulEquiv.inv'_symm_apply, Function.comp_apply,
    InvMemClass.coe_inv, inv_inv, smul_unop_minNormalMulOpEquiv]

/-- Equivalent basepoint characterization $\psi(m) \cdot \omega = m^{-1} \cdot \omega$. -/
theorem minNormalMulEquiv_smul {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hne : M ≠ N) (ω : Ω) (m : M) : (minNormalMulEquiv hM hN hne ω m : G) • ω = (m : G)⁻¹ • ω := by
  have h := inv_minNormalMulEquiv_smul hM hN hne ω m⁻¹
  rwa [map_inv, InvMemClass.coe_inv, inv_inv, InvMemClass.coe_inv] at h

end GeneralQuasiprimitive

section FiniteQuasiprimitive
variable {G : Type*} (Ω : Type*) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω]
  [Nontrivial Ω] [IsQuasiPreprimitive G Ω]
include Ω

/-- Every nontrivial abelian normal subgroup $N \trianglelefteq G$ is self-centralizing. -/
theorem centralizer_eq_self_of_isQuasiPreprimitive_of_isMulCommutative {N : Subgroup G}
    (hN : N.Normal) (hne : N ≠ ⊥) [IsMulCommutative N] : Subgroup.centralizer (N : Set G) = N := by
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hne
  have hle : N ≤ Subgroup.centralizer (N : Set G) := fun n hn ↦
    Subgroup.mem_centralizer_iff.mpr fun m hm ↦
      congrArg Subtype.val (mul_comm' (⟨m, hm⟩ : N) ⟨n, hn⟩)
  exact (eq_centralizer_of_isPretransitive_of_le_centralizer Ω hle).symm

/-- For distinct minimal normal subgroups $M \neq N$, $C_G(M) = N$. -/
theorem centralizer_eq_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) :
    Subgroup.centralizer (M : Set G) = N :=
  have := hM.normal; have := hN.normal
  have : IsPretransitive M Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot M hM.ne_bot
  have : IsPretransitive N Ω := IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN.ne_bot
  (eq_centralizer_of_isPretransitive_of_le_centralizer Ω (hM.le_centralizer_of_ne hN hne)).symm

/-- Distinct minimal normal subgroups $M \neq N$ are nonabelian. -/
theorem not_isMulCommutative_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : ¬ IsMulCommutative M := fun _ ↦
  hne ((centralizer_eq_self_of_isQuasiPreprimitive_of_isMulCommutative Ω hM.normal hM.ne_bot).symm
    |>.trans (centralizer_eq_of_isMinimalNormal_of_ne Ω hM hN hne))

/-- Distinct minimal normal subgroups $M \neq N$ are perfect. -/
theorem isPerfect_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : Group.IsPerfect M :=
  (hM.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left
    (not_isMulCommutative_of_isMinimalNormal_of_ne Ω hM hN hne)).1

/-- Distinct minimal normal subgroups $M \neq N$ are centerless ($Z(M) = \bot$). -/
theorem center_eq_bot_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : Subgroup.center M = ⊥ :=
  (hM.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left
    (not_isMulCommutative_of_isMinimalNormal_of_ne Ω hM hN hne)).2

/-- **Two-minimal-normal bound**: if $M \neq N$ are minimal normal, every minimal normal subgroup
$L$ equals $M$ or $N$. -/
theorem eq_or_eq_of_isMinimalNormal {M N L : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N)
    (hL : PaperLib.Subgroup.IsMinimalNormal L) : L = M ∨ L = N := by
  by_cases hLM : L = M
  · exact Or.inl hLM
  · exact Or.inr <| (centralizer_eq_of_isMinimalNormal_of_ne Ω hM hL (Ne.symm hLM)).symm.trans
      (centralizer_eq_of_isMinimalNormal_of_ne Ω hM hN hne)

/-- For distinct minimal normal subgroups $M \neq N$, $\mathrm{Soc}(G) = M \sqcup N$. -/
theorem socle_eq_sup_of_isMinimalNormal_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : Subgroup.socle G = M ⊔ N := by
  refine le_antisymm (Subgroup.socle_le_iff.mpr fun L hL ↦ ?_)
    (sup_le (Subgroup.le_socle_of_isMinimalNormal hM) (Subgroup.le_socle_of_isMinimalNormal hN))
  rcases eq_or_eq_of_isMinimalNormal Ω hM hN hne (isMinimalNormal_to_paperLib hL) with rfl | rfl
  · exact le_sup_left
  · exact le_sup_right

/-- Canonical internal direct-product isomorphism $M \times N \simeq^* \mathrm{Soc}(G)$ for
distinct minimal normal subgroups $M \neq N$. -/
noncomputable def prodMulEquivSocle {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : (M × N) ≃* Subgroup.socle G :=
  have := hM.normal; have := hN.normal
  (Subgroup.prodMulEquivSupOfNormal (hM.inf_eq_bot_of_ne hN hne)).trans
    (MulEquiv.subgroupCongr (socle_eq_sup_of_isMinimalNormal_of_ne Ω hM hN hne).symm)

/-- Coercion to $G$ of `prodMulEquivSocle` as $(p.1 : G) * (p.2 : G)$. -/
@[simp, grind =] lemma prodMulEquivSocle_apply {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) (p : M × N) :
    (prodMulEquivSocle Ω hM hN hne p : G) = (p.1 : G) * (p.2 : G) := rfl

end FiniteQuasiprimitive

/-- **Homogeneous direct-power theorem**: for finite $G$ acting faithfully and quasiprimitively on
nontrivial $\Omega$, $\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k) \to T)$ for some $k > 0$ and
finite simple group $T$. -/
theorem exists_socle_mulEquiv_finPi_simple.{u, v} {G : Type u} (Ω : Type v) [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsQuasiPreprimitive G Ω] :
    ∃ (k : ℕ) (_ : 0 < k) (T : Type u) (_ : Group T) (_ : Finite T) (_ : IsSimpleGroup T),
      Nonempty (Subgroup.socle G ≃* (Fin k → T)) := by
  have := nontrivial_of_isPretransitive_of_nontrivial (G := G) Ω
  obtain ⟨M, hM, _⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := G)
    (K := ⊤) top_ne_bot
  by_cases hAll : ∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = M
  · have hSoc : Subgroup.socle G = M := le_antisymm
      (Subgroup.socle_le_iff.mpr fun N hN ↦ (hAll N (isMinimalNormal_to_paperLib hN)).le)
      (Subgroup.le_socle_of_isMinimalNormal hM)
    obtain ⟨k, T, hk, hSimp, ⟨eM⟩⟩ := Subgroup.exists_isSimpleGroup_finPi_of_isMinimalNormal hM
    exact ⟨k, by omega, ↥T, inferInstance, inferInstance, hSimp,
      ⟨(MulEquiv.subgroupCongr hSoc).trans eM⟩⟩
  · push Not at hAll; obtain ⟨N, hN, hNM⟩ := hAll; have hne : M ≠ N := Ne.symm hNM
    obtain ⟨m, T, hm, hSimp, ⟨eM⟩⟩ := Subgroup.exists_isSimpleGroup_finPi_of_isMinimalNormal hM
    obtain ⟨ω⟩ : Nonempty Ω := inferInstance
    let eProd : (M × N) ≃* (Fin (m + m) → T) :=
      (MulEquiv.prodCongr eM ((minNormalMulEquiv hM hN hne ω).symm.trans eM)).trans
        { toFun := fun p k ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
          invFun := fun f ↦ (fun i ↦ f (finSumFinEquiv (Sum.inl i)),
            fun j ↦ f (finSumFinEquiv (Sum.inr j)))
          left_inv := fun _ ↦ Prod.ext
            (funext fun _ ↦ by simp only [finSumFinEquiv.symm_apply_apply, Sum.elim_inl])
            (funext fun _ ↦ by simp only [finSumFinEquiv.symm_apply_apply, Sum.elim_inr])
          right_inv := fun f ↦ funext fun k ↦ by
            dsimp only; rcases h : finSumFinEquiv.symm k with i | j
            · rw [Sum.elim_inl, ← h, finSumFinEquiv.apply_symm_apply]
            · rw [Sum.elim_inr, ← h, finSumFinEquiv.apply_symm_apply]
          map_mul' := fun _ _ ↦ funext fun k ↦ by
            simp only [Pi.mul_apply]; rcases finSumFinEquiv.symm k with i | j <;> rfl }
    exact ⟨m + m, by omega, ↥T, inferInstance, inferInstance, hSimp,
      ⟨(prodMulEquivSocle Ω hM hN hne).symm.trans eProd⟩⟩

private lemma semisimple_socle_of_no_comm_isMinimalNormal {H : Type*} [Group H] [Finite H]
    [Nontrivial H] (hno : ∀ M : Subgroup H, PaperLib.Subgroup.IsMinimalNormal M →
      ¬ IsMulCommutative M) :
    ¬ Group.IsSolvable (Subgroup.socle H) ∧ Group.IsPerfect (Subgroup.socle H) ∧
      Subgroup.center (Subgroup.socle H) = ⊥ ∧ Subgroup.solvableRadical H = ⊥ ∧
      Subgroup.centralizer (Subgroup.socle H : Set H) = ⊥ := by
  have hsol : Subgroup.solvableRadical H = ⊥ := by
    by_contra hne
    obtain ⟨M, hM, hMR⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hne
    have hsolvM := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hMR)
    exact hno M hM (hM.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_right fun ⟨_, _⟩ ↦
      have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot
      Group.IsPerfect.not_isSolvable M hsolvM)
  have hcent : Subgroup.centralizer (Subgroup.socle H : Set H) = ⊥ := by
    by_contra hne
    obtain ⟨M, hM, hMC⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hne
    exact hno M hM (.of_comm fun a b ↦ Subtype.ext <|
      (Subgroup.mem_centralizer_iff.mp (hMC b.property)) a.val
        (Subgroup.le_socle_of_isMinimalNormal hM a.property))
  have hperf : Group.IsPerfect (Subgroup.socle H) := ⟨Subgroup.map_subtype_inj.mp <| by
    rw [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype]
    refine le_antisymm (Subgroup.commutator_le_left _ _) (Subgroup.socle_le_iff.mpr fun N hN ↦ ?_)
    have hN' := isMinimalNormal_to_paperLib hN
    have hP := (hN'.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left (hno N hN')).1
    have hNN : ⁅N, N⁆ = N := by
      have hmap := congrArg (Subgroup.map N.subtype) hP.commutator_eq_top
      rwa [_root_.commutator_def, Subgroup.map_commutator, Subgroup.map_top,
        Subgroup.range_subtype] at hmap
    exact hNN ▸ Subgroup.commutator_mono (Subgroup.le_socle hN) (Subgroup.le_socle hN)⟩
  have hZ : Subgroup.center (Subgroup.socle H) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    have hmem : (z : H) ∈ Subgroup.centralizer (Subgroup.socle H : Set H) :=
      Subgroup.mem_centralizer_iff.mpr fun s hs ↦
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hz ⟨s, hs⟩)
    rw [hcent, Subgroup.mem_bot] at hmem; exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
  have : Nontrivial (Subgroup.socle H) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr Subgroup.socle_ne_bot_of_finite
  exact ⟨Group.IsPerfect.not_isSolvable (Subgroup.socle H), hperf, hZ, hsol, hcent⟩

/-- **Socle dichotomy for finite faithful quasiprimitive actions**: either $\mathrm{Soc}(G)$ is
the unique minimal normal subgroup and acts regularly as an elementary abelian $p$-group of order
$|\Omega| = p^d$, or $\mathrm{Soc}(G)$ is non-solvable, perfect, and centerless with
$\mathrm{Sol}(G) = \bot$ and $C_G(\mathrm{Soc}(G)) = \bot$ (mutually exclusive). -/
theorem quasiprimitive_socle_dichotomy {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsQuasiPreprimitive G Ω] :
    Xor
      (PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
        (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
        IsRegular (Subgroup.socle G) Ω ∧
        ∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧
          Nonempty (Subgroup.socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
          Nat.card (Subgroup.socle G) = p ^ d ∧ Nat.card Ω = p ^ d)
      (¬ Group.IsSolvable (Subgroup.socle G) ∧ Group.IsPerfect (Subgroup.socle G) ∧
        Subgroup.center (Subgroup.socle G) = ⊥ ∧ Subgroup.solvableRadical G = ⊥ ∧
        Subgroup.centralizer (Subgroup.socle G : Set G) = ⊥) := by
  have := nontrivial_of_isPretransitive_of_nontrivial (G := G) Ω
  by_cases hex : ∃ A : Subgroup G, PaperLib.Subgroup.IsMinimalNormal A ∧ IsMulCommutative A
  · obtain ⟨A, hA, hComm⟩ := hex
    have huniq : ∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = A := fun M hM ↦ by
      by_contra hne
      exact not_isMulCommutative_of_isMinimalNormal_of_ne Ω hA hM (Ne.symm hne) hComm
    have hSocA : Subgroup.socle G = A := le_antisymm
      (Subgroup.socle_le_iff.mpr fun M hM ↦ (huniq M (isMinimalNormal_to_paperLib hM)).le)
      (Subgroup.le_socle_of_isMinimalNormal hA)
    have hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := hSocA ▸ hA
    have hSocComm : IsMulCommutative (Subgroup.socle G) :=
      let e := MulEquiv.subgroupCongr hSocA
      .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])
    have hReg : IsRegular (Subgroup.socle G) Ω :=
      isRegular_of_isQuasiPreprimitive_of_isMulCommutative hSocMin.normal hSocMin.ne_bot
    obtain ⟨p, d, hp, hd, ⟨e⟩⟩ :=
      Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative hSocMin
    have : NeZero p := ⟨hp.ne_zero⟩
    have hcard : Nat.card (Subgroup.socle G) = p ^ d := by
      rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, Nat.card_fin]
    exact Or.inl ⟨⟨hSocMin, fun M hM ↦ (huniq M hM).trans hSocA.symm, hReg,
      ⟨p, d, hp, hd, ⟨e⟩, hcard, hReg.natCard_eq.symm.trans hcard⟩⟩,
      fun hns ↦ hns.1 (Group.isSolvable_of_comm hSocComm.is_comm.comm)⟩
  · push Not at hex; have hsemi := semisimple_socle_of_no_comm_isMinimalNormal hex
    refine Or.inr ⟨hsemi, fun haff ↦ ?_⟩
    obtain ⟨_, _, _, _, ⟨e⟩, _, _⟩ := haff.2.2.2
    exact hsemi.1 (Group.isSolvable_of_comm
      (fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])))

end QuasiprimitiveSocle

/-! ### Galois's affine socle theorem and almost simple criterion -/

section GaloisAndAlmostSimple

/-- Any regular subgroup $V \le G$ complements every point stabilizer $G_\omega$ inside $G$. -/
theorem IsRegular.isComplement'_stabilizer {G Ω : Type*} [Group G] [MulAction G Ω]
    {V : Subgroup G} (hV : IsRegular V Ω) (ω : Ω) : V.IsComplement' (stabilizer G ω) := by
  have := hV.isPretransitive
  refine Subgroup.isComplement'_stabilizer ω
    (fun v hv ↦ (isSemiregular_iff_eq_one_of_smul_eq V Ω).mp hV.isSemiregular v ω hv) fun g ↦ ?_
  obtain ⟨v, hv⟩ := exists_smul_eq V (g • ω) ω; exact ⟨v, hv⟩

/-- Canonical internal semidirect-product isomorphism $V \rtimes G_\omega \simeq^* G$ for a regular
normal subgroup $V \trianglelefteq G$. -/
noncomputable def IsRegular.semidirectProductStabilizerMulEquiv {G Ω : Type*} [Group G]
    [MulAction G Ω] {V : Subgroup G} [V.Normal] (hV : IsRegular V Ω) (ω : Ω) :
    V ⋊[(V.normalizerMonoidHom).comp
      (Subgroup.inclusion (V.normalizer_eq_top ▸ le_top))] (stabilizer G ω) ≃* G :=
  SemidirectProduct.mulEquivSubgroup (hV.isComplement'_stabilizer ω)

/-- Evaluation of `IsRegular.semidirectProductStabilizerMulEquiv` on semidirect pairs. -/
@[simp, grind =] lemma IsRegular.semidirectProductStabilizerMulEquiv_apply {G Ω : Type*} [Group G]
    [MulAction G Ω] {V : Subgroup G} [V.Normal] (hV : IsRegular V Ω) (ω : Ω) (x) :
    hV.semidirectProductStabilizerMulEquiv ω x = (x.left : G) * (x.right : G) := rfl

section SolvableQuasiprimitive
variable {G Ω : Type*} [Group G] [Finite G] [Group.IsSolvable G] [MulAction G Ω]
  [FaithfulSMul G Ω] [Nontrivial Ω] [IsQuasiPreprimitive G Ω]

private lemma affine_branch_of_isSolvable :
    PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
      (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
      IsRegular (Subgroup.socle G) Ω ∧
      ∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧
        Nonempty (Subgroup.socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
        Nat.card (Subgroup.socle G) = p ^ d ∧ Nat.card Ω = p ^ d :=
  (quasiprimitive_socle_dichotomy (G := G) (Ω := Ω)).elim (·.1) fun h ↦ (h.1.1 inferInstance).elim

/-- In a finite solvable faithful quasiprimitive action, $\mathrm{Soc}(G)$ acts regularly. -/
theorem isRegular_socle_of_isSolvable : IsRegular (Subgroup.socle G) Ω :=
  (affine_branch_of_isSolvable (G := G) (Ω := Ω)).2.2.1

/-- In a finite solvable faithful quasiprimitive action, $\mathrm{Soc}(G) \sqcup G_\omega = \top$.
-/
theorem socle_sup_stabilizer_eq_top_of_isSolvable (ω : Ω) :
    Subgroup.socle G ⊔ stabilizer G ω = ⊤ :=
  ((isRegular_socle_of_isSolvable (G := G) (Ω := Ω)).isComplement'_stabilizer ω).sup_eq_top

/-- In a finite solvable faithful quasiprimitive action, $\mathrm{Soc}(G) \sqcap G_\omega = \bot$.
-/
theorem socle_inf_stabilizer_eq_bot_of_isSolvable (ω : Ω) :
    Subgroup.socle G ⊓ stabilizer G ω = ⊥ :=
  disjoint_iff.mp
    ((isRegular_socle_of_isSolvable (G := G) (Ω := Ω)).isComplement'_stabilizer ω).disjoint

/-- Canonical semidirect-product equivalence $\mathrm{Soc}(G) \rtimes G_\omega \simeq^* G$. -/
noncomputable def socleSemidirectStabilizerMulEquiv (ω : Ω) :
    Subgroup.socle G ⋊[((Subgroup.socle G).normalizerMonoidHom).comp
      (Subgroup.inclusion ((Subgroup.socle G).normalizer_eq_top ▸ le_top))] (stabilizer G ω) ≃*
      G :=
  (isRegular_socle_of_isSolvable (G := G) (Ω := Ω)).semidirectProductStabilizerMulEquiv ω

/-- Evaluation of `socleSemidirectStabilizerMulEquiv ω` on semidirect pairs. -/
@[simp, grind =] lemma socleSemidirectStabilizerMulEquiv_apply (ω : Ω) (x) :
    socleSemidirectStabilizerMulEquiv (G := G) ω x = (x.left : G) * (x.right : G) := rfl

/-- **Galois's affine socle theorem**: for finite solvable $G$ acting faithfully and
quasiprimitively (in particular primitively) on nontrivial $\Omega$ with basepoint $\omega$,
$\mathrm{Soc}(G)$ is the unique minimal normal subgroup, acts regularly as an elementary abelian
$p$-group of order $|\Omega| = p^d$, is self-centralizing, and complements $G_\omega$ with
$\mathrm{Soc}(G) \rtimes G_\omega \simeq^* G$. -/
theorem galois_affine_socle_of_isSolvable (ω : Ω) :
    PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) ∧
      (∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = Subgroup.socle G) ∧
      IsRegular (Subgroup.socle G) Ω ∧
      (∃ (p d : ℕ), p.Prime ∧ 1 ≤ d ∧
        Nonempty (Subgroup.socle G ≃* (Fin d → Multiplicative (ZMod p))) ∧
        Nat.card (Subgroup.socle G) = p ^ d ∧ Nat.card Ω = p ^ d) ∧
      Subgroup.centralizer (Subgroup.socle G : Set G) = Subgroup.socle G ∧
      Subgroup.socle G ⊔ stabilizer G ω = ⊤ ∧ Subgroup.socle G ⊓ stabilizer G ω = ⊥ ∧
      Nonempty (Subgroup.socle G ⋊[((Subgroup.socle G).normalizerMonoidHom).comp
        (Subgroup.inclusion ((Subgroup.socle G).normalizer_eq_top ▸ le_top))] (stabilizer G ω) ≃*
        G) := by
  have haff := affine_branch_of_isSolvable (G := G) (Ω := Ω)
  obtain ⟨_, _, _, _, ⟨e⟩, _, _⟩ := haff.2.2.2
  have : IsMulCommutative (Subgroup.socle G) :=
    .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])
  exact ⟨haff.1, haff.2.1, haff.2.2.1, haff.2.2.2,
    centralizer_eq_self_of_isQuasiPreprimitive_of_isMulCommutative Ω inferInstance
      (socle_ne_bot_of_isQuasiPreprimitive Ω),
    socle_sup_stabilizer_eq_top_of_isSolvable ω, socle_inf_stabilizer_eq_bot_of_isSolvable ω,
    ⟨socleSemidirectStabilizerMulEquiv ω⟩⟩

end SolvableQuasiprimitive

/-- **Almost simple criterion (socle form)**: if finite $G$ acts faithfully and quasiprimitively on
nontrivial $\Omega$ with unique minimal normal subgroup $T$ that is nonabelian simple, then
$T = \mathrm{Soc}(G)$ is an almost-simple socle of $G$. -/
theorem isAlmostSimpleSocle_of_isQuasiPreprimitive_of_unique_isMinimalNormal {G : Type*}
    (Ω : Type*) [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω]
    [IsQuasiPreprimitive G Ω] {T : Subgroup G} (hT : PaperLib.Subgroup.IsMinimalNormal T)
    (huniq : ∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = T)
    [Group.IsNonabelianSimple T] :
    T.IsAlmostSimpleSocle ∧ Subgroup.socle G = T := by
  have hSocT : Subgroup.socle G = T := le_antisymm
    (Subgroup.socle_le_iff.mpr fun M hM ↦ (huniq M (isMinimalNormal_to_paperLib hM)).le)
    (Subgroup.le_socle_of_isMinimalNormal hT)
  have hcent : Subgroup.centralizer (T : Set G) = ⊥ := by
    rcases quasiprimitive_socle_dichotomy (G := G) (Ω := Ω) with ⟨haff, _⟩ | ⟨hns, _⟩
    · exfalso; obtain ⟨_, _, _, _, ⟨e⟩, _, _⟩ := haff.2.2.2
      let eT : T ≃* (Fin _ → Multiplicative (ZMod _)) := (MulEquiv.subgroupCongr hSocT.symm).trans e
      exact Group.IsNonabelianSimple.not_isMulCommutative (G := T)
        (.of_comm fun a b ↦ eT.injective (by rw [map_mul, map_mul, mul_comm]))
    · exact hSocT ▸ hns.2.2.2.2
  exact ⟨⟨hT.normal, inferInstance, hcent⟩, hSocT⟩

/-- **Almost simple criterion**: if finite $G$ acts faithfully and quasiprimitively on nontrivial
$\Omega$ with unique minimal normal subgroup $T$ that is nonabelian simple, then $G$ is almost
simple. -/
theorem isAlmostSimple_of_isQuasiPreprimitive_of_unique_isMinimalNormal {G : Type*} (Ω : Type*)
    [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω]
    [IsQuasiPreprimitive G Ω] {T : Subgroup G} (hT : PaperLib.Subgroup.IsMinimalNormal T)
    (huniq : ∀ M : Subgroup G, PaperLib.Subgroup.IsMinimalNormal M → M = T)
    [Group.IsNonabelianSimple T] :
    Group.IsAlmostSimple G :=
  ⟨⟨T, (isAlmostSimpleSocle_of_isQuasiPreprimitive_of_unique_isMinimalNormal Ω hT huniq).1⟩⟩

end GaloisAndAlmostSimple

/-! ### Affine, almost simple, diagonal-socle, and non-quasiprimitive witnesses -/

section ConcreteWitnesses

/-- Witness (a): $\mathrm{Sym}(3)$ on $\mathrm{Fin}(3)$ is faithful, primitive, and solvable of
affine type, with regular socle $A_3$ of order $3$ complementing $\mathrm{Stab}(0)$. -/
theorem affine_socle_witness_perm_fin_three :
    FaithfulSMul (Equiv.Perm (Fin 3)) (Fin 3) ∧ IsPreprimitive (Equiv.Perm (Fin 3)) (Fin 3) ∧
      Group.IsSolvable (Equiv.Perm (Fin 3)) ∧
      Subgroup.socle (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      IsRegular (Subgroup.socle (Equiv.Perm (Fin 3))) (Fin 3) ∧
      Nat.card (Subgroup.socle (Equiv.Perm (Fin 3))) = 3 ∧
      Subgroup.socle (Equiv.Perm (Fin 3)) ⊔ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) = ⊤ ∧
      Subgroup.socle (Equiv.Perm (Fin 3)) ⊓ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) = ⊥ := by
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  have hReg := isRegular_socle_of_isSolvable (G := Equiv.Perm (Fin 3)) (Ω := Fin 3)
  exact ⟨inferInstance, inferInstance, this, Subgroup.socle_perm_fin_three, hReg,
    by rw [hReg.natCard_eq, Nat.card_fin],
    socle_sup_stabilizer_eq_top_of_isSolvable (G := Equiv.Perm (Fin 3)) (0 : Fin 3),
    socle_inf_stabilizer_eq_bot_of_isSolvable (G := Equiv.Perm (Fin 3)) (0 : Fin 3)⟩

private lemma natCard_alternatingGroup_fin_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  have hmul : Nat.card (alternatingGroup (Fin 5)) * 2 = 120 := by
    have h := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at h; exact h
  omega

/-- Witness (b), alternating case: $A_5$ on $\mathrm{Fin}(5)$ is faithful, primitive, and almost
simple with non-regular socle $\top$ of order $60$. -/
theorem almostSimple_primitive_witness_alternatingGroup_fin_five :
    FaithfulSMul (alternatingGroup (Fin 5)) (Fin 5) ∧
      IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      Group.IsAlmostSimple (alternatingGroup (Fin 5)) ∧
      Subgroup.socle (alternatingGroup (Fin 5)) = ⊤ ∧
      Nat.card (Subgroup.socle (alternatingGroup (Fin 5))) = 60 ∧
      ¬ IsRegular (Subgroup.socle (alternatingGroup (Fin 5))) (Fin 5) := by
  have hcard : Nat.card (Subgroup.socle (alternatingGroup (Fin 5))) = 60 := by
    rw [Subgroup.socle_alternatingGroup_fin_five, Subgroup.card_top,
      natCard_alternatingGroup_fin_five]
  refine ⟨inferInstance, alternatingGroup.isPreprimitive_of_three_le_card (Fin 5) (by simp),
    inferInstance, Subgroup.socle_alternatingGroup_fin_five, hcard, fun hReg ↦ ?_⟩
  have hEq := hReg.natCard_eq; rw [hcard, Nat.card_fin] at hEq; omega

/-- Witness (b), symmetric case: $\mathrm{Sym}(5)$ on $\mathrm{Fin}(5)$ is faithful, primitive,
and almost simple with non-regular socle $A_5$ of order $60$. -/
theorem almostSimple_primitive_witness_perm_fin_five :
    FaithfulSMul (Equiv.Perm (Fin 5)) (Fin 5) ∧ IsPreprimitive (Equiv.Perm (Fin 5)) (Fin 5) ∧
      Group.IsAlmostSimple (Equiv.Perm (Fin 5)) ∧
      Subgroup.socle (Equiv.Perm (Fin 5)) = alternatingGroup (Fin 5) ∧
      Nat.card (Subgroup.socle (Equiv.Perm (Fin 5))) = 60 ∧
      ¬ IsRegular (Subgroup.socle (Equiv.Perm (Fin 5))) (Fin 5) := by
  have hcard : Nat.card (Subgroup.socle (Equiv.Perm (Fin 5))) = 60 := by
    rw [Subgroup.socle_perm_fin_five, natCard_alternatingGroup_fin_five]
  refine ⟨inferInstance, inferInstance, inferInstance, Subgroup.socle_perm_fin_five, hcard,
    fun hReg ↦ ?_⟩
  have hEq := hReg.natCard_eq; rw [hcard, Nat.card_fin] at hEq; omega

namespace TwoSided
/-- Scoped two-sided translation action of $T \times T$ on $T$: $(g, h) \cdot x = g x h^{-1}$. -/
scoped instance twoSidedMulAction (T : Type*) [Group T] : MulAction (T × T) T where
  smul p x := p.1 * x * p.2⁻¹
  one_smul x := by change 1 * x * 1⁻¹ = x; simp
  mul_smul p q x := by
    change (p.1 * q.1) * x * (p.2 * q.2)⁻¹ = p.1 * (q.1 * x * q.2⁻¹) * p.2⁻¹; simp [mul_assoc]

/-- Evaluation of the scoped two-sided action of $T \times T$ on $T$. -/
@[simp, grind =] lemma twoSidedMulAction_smul {T : Type*} [Group T] (p : T × T) (x : T) :
    p • x = p.1 * x * p.2⁻¹ := rfl
end TwoSided

open scoped TwoSided

/-- For any nonabelian simple $T$, the two-sided action of $T \times T$ on $T$ is faithful. -/
theorem twoSidedMulAction_faithfulSMul (T : Type*) [Group T] [Group.IsNonabelianSimple T] :
    FaithfulSMul (T × T) T := by
  refine ⟨fun {p q} hEq ↦ ?_⟩
  have h1 : p.1 * p.2⁻¹ = q.1 * q.2⁻¹ := by simpa using hEq 1
  have hc_eq : q.1⁻¹ * p.1 = q.2⁻¹ * p.2 := by
    calc q.1⁻¹ * p.1 = q.1⁻¹ * (p.1 * p.2⁻¹) * p.2 := by simp [mul_assoc]
      _ = q.2⁻¹ * p.2 := by rw [h1]; simp
  have hc_mem : q.1⁻¹ * p.1 ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun x ↦ by
    have hx : p.1 * x * p.2⁻¹ = q.1 * x * q.2⁻¹ := hEq x
    calc x * (q.1⁻¹ * p.1) = q.1⁻¹ * (q.1 * x * q.2⁻¹) * p.2 := by rw [hc_eq]; simp [mul_assoc]
      _ = (q.1⁻¹ * p.1) * x := by rw [← hx]; simp [mul_assoc]
  rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hc_mem
  exact Prod.ext (inv_mul_eq_one.mp hc_mem).symm
    (inv_mul_eq_one.mp (hc_eq.symm.trans hc_mem)).symm

/-- For any nonabelian simple $T$, the two-sided action of $T \times T$ on $T$ is primitive. -/
theorem twoSidedMulAction_isPreprimitive (T : Type*) [Group T] [Group.IsNonabelianSimple T] :
    IsPreprimitive (T × T) T := by
  have htr : IsPretransitive (T × T) T := ⟨fun x y ↦ ⟨(y * x⁻¹, 1), by simp⟩⟩
  rw [isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (T × T) (1 : T)]
  refine ⟨htr, ?_, fun H hlt ↦ ?_⟩
  · intro htop; obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have hmem : (a, (1 : T)) ∈ stabilizer (T × T) (1 : T) := htop.symm ▸ Subgroup.mem_top _
    exact ha (by simpa [mem_stabilizer_iff] using hmem)
  · have hdiag : ∀ t : T, (t, t) ∈ H := fun t ↦ hlt.le (by simp [mem_stabilizer_iff])
    obtain ⟨p, hpH, hpNot⟩ := exists_mem_notMem_of_lt hlt
    have hpne : p.1 ≠ p.2 := fun hEq ↦ hpNot (by simp [mem_stabilizer_iff, hEq])
    let K : Subgroup T := H.comap (MonoidHom.inl T T)
    have hK_norm : K.Normal := ⟨fun x hx t ↦ by
      change (t * x * t⁻¹, (1 : T)) ∈ H
      have hc : (t, t) * (x, (1 : T)) * (t, t)⁻¹ = (t * x * t⁻¹, (1 : T)) := by ext <;> simp
      exact hc ▸ H.mul_mem (H.mul_mem (hdiag t) hx) (H.inv_mem (hdiag t))⟩
    have hK_ne : K ≠ ⊥ := fun hbot ↦ by
      have hmem : p.1 * p.2⁻¹ ∈ K := by
        change (p.1 * p.2⁻¹, (1 : T)) ∈ H
        have hm : p * (p.2⁻¹, p.2⁻¹) = (p.1 * p.2⁻¹, (1 : T)) := by ext <;> simp
        exact hm ▸ H.mul_mem hpH (hdiag p.2⁻¹)
      rw [hbot, Subgroup.mem_bot, mul_inv_eq_one] at hmem; exact hpne hmem
    have hK_top : K = ⊤ := hK_norm.eq_bot_or_eq_top.resolve_left hK_ne
    refine top_unique fun q _ ↦ ?_
    have hfst : q.1 * q.2⁻¹ ∈ K := hK_top.symm ▸ Subgroup.mem_top _
    have hd : (q.1 * q.2⁻¹, (1 : T)) * (q.2, q.2) = q := by ext <;> simp
    exact hd ▸ H.mul_mem hfst (hdiag q.2)

/-- In $T \times T$ for simple $T$, $T \times \{1\} = \ker(\mathrm{snd})$ is minimal normal. -/
theorem twoSidedMulAction_isMinimalNormal_sndKer (T : Type*) [Group T] [IsSimpleGroup T] :
    PaperLib.Subgroup.IsMinimalNormal (MonoidHom.snd T T).ker := by
  refine ⟨inferInstance, fun hbot ↦ ?_, fun K hK hKle ↦ ?_⟩
  · obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have hmem : (a, (1 : T)) ∈ (MonoidHom.snd T T).ker := rfl
    rw [hbot, Subgroup.mem_bot] at hmem; exact ha (congrArg Prod.fst hmem)
  · have hnorm : (K.map (MonoidHom.fst T T)).Normal :=
      Subgroup.Normal.map hK _ fun x ↦ ⟨(x, 1), rfl⟩
    rcases hnorm.eq_bot_or_eq_top with hbot | htop
    · left; refine eq_bot_iff.mpr fun p hp ↦ Subgroup.mem_bot.mpr <| Prod.ext ?_ (hKle hp)
      exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem (MonoidHom.fst T T) hp)
    · right; refine le_antisymm hKle fun p hp ↦ ?_
      obtain ⟨q, hqK, hq1⟩ := Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top p.1)
      exact (Prod.ext hq1 ((hKle hqK).trans (Eq.symm hp)) : q = p) ▸ hqK

/-- In $T \times T$ for simple $T$, $\{1\} \times T = \ker(\mathrm{fst})$ is minimal normal. -/
theorem twoSidedMulAction_isMinimalNormal_fstKer (T : Type*) [Group T] [IsSimpleGroup T] :
    PaperLib.Subgroup.IsMinimalNormal (MonoidHom.fst T T).ker := by
  let e : (T × T) ≃* (T × T) := MulEquiv.prodComm
  have h := (twoSidedMulAction_isMinimalNormal_sndKer T).map_mulEquiv e
  have heq : (MonoidHom.snd T T).ker.map (e : T × T →* T × T) = (MonoidHom.fst T T).ker := by
    ext ⟨a, b⟩
    exact ⟨fun ⟨⟨_, _⟩, hy, hxy⟩ ↦ by cases hxy; exact hy, fun ha ↦ ⟨(b, a), ha, rfl⟩⟩
  rwa [heq] at h

/-- Witness (c): the two-sided action of $A_5 \times A_5$ on $A_5$ is faithful and primitive,
attaining two distinct regular minimal normal subgroups of order $60$. -/
theorem twoSidedMulAction_witness_alternatingGroup_fin_five :
    let T := alternatingGroup (Fin 5)
    let M : Subgroup (T × T) := (MonoidHom.snd T T).ker
    let N : Subgroup (T × T) := (MonoidHom.fst T T).ker
    FaithfulSMul (T × T) T ∧ IsPreprimitive (T × T) T ∧
      PaperLib.Subgroup.IsMinimalNormal M ∧ PaperLib.Subgroup.IsMinimalNormal N ∧ M ≠ N ∧
      IsRegular M T ∧ IsRegular N T ∧ Nat.card M = 60 ∧ Nat.card N = 60 ∧
      Subgroup.socle (T × T) = M ⊔ N := by
  let T := alternatingGroup (Fin 5)
  let M : Subgroup (T × T) := (MonoidHom.snd T T).ker
  let N : Subgroup (T × T) := (MonoidHom.fst T T).ker
  have hF := twoSidedMulAction_faithfulSMul T; have hP := twoSidedMulAction_isPreprimitive T
  have hM := twoSidedMulAction_isMinimalNormal_sndKer T
  have hN := twoSidedMulAction_isMinimalNormal_fstKer T
  have hne : M ≠ N := fun hEq ↦ by
    obtain ⟨a, ha⟩ := exists_ne (1 : T)
    have hmem : (a, (1 : T)) ∈ N := hEq ▸ (rfl : (a, (1 : T)) ∈ M)
    exact ha hmem
  have hRegM := isRegular_of_isMinimalNormal_of_ne (Ω := T) hM hN hne
  have hRegN := isRegular_of_isMinimalNormal_of_ne (Ω := T) hN hM hne.symm
  exact ⟨hF, hP, hM, hN, hne, hRegM, hRegN,
    hRegM.natCard_eq.trans natCard_alternatingGroup_fin_five,
    hRegN.natCard_eq.trans natCard_alternatingGroup_fin_five,
    socle_eq_sup_of_isMinimalNormal_of_ne T hM hN hne⟩

/-- Witness (d): the regular left-translation action of
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on itself is faithful and regular (hence
transitive), yet neither quasiprimitive nor primitive. -/
theorem not_isQuasiPreprimitive_multiplicative_zmod_four :
    FaithfulSMul (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      IsRegular (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      ¬ IsQuasiPreprimitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      ¬ IsPreprimitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
  have hnotQ : ¬ IsQuasiPreprimitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
    intro hQ; let N : Subgroup (Multiplicative (ZMod 4)) := (powMonoidHom 2).ker
    have hN_ne : N ≠ ⊥ := fun hbot ↦ by
      have hmem : Multiplicative.ofAdd (2 : ZMod 4) ∈ N := by decide
      rw [hbot, Subgroup.mem_bot] at hmem; revert hmem; decide
    have htr : IsPretransitive N (Multiplicative (ZMod 4)) :=
      IsQuasiPreprimitive.isPretransitive_of_normal_of_ne_bot N hN_ne
    obtain ⟨⟨g, hg⟩, hEq⟩ := @exists_smul_eq _ _ _ htr (1 : Multiplicative (ZMod 4))
      (Multiplicative.ofAdd (1 : ZMod 4))
    have hg1 : g = Multiplicative.ofAdd (1 : ZMod 4) := by simpa using hEq
    rw [hg1] at hg; have hpow : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := hg
    revert hpow; decide
  exact ⟨inferInstance, isRegular_self (Multiplicative (ZMod 4)), hnotQ,
    fun _ ↦ hnotQ inferInstance⟩

end ConcreteWitnesses

end MulAction
