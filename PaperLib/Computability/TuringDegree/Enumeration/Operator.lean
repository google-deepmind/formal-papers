module

public import PaperLib.Computability.TuringDegree.Enumeration.Basic
public import TauCeti.Computability.Hierarchy.One

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Friedberg--Rogers Enumeration Operators, Enumeration Degrees, and Turing Embeddings

Friedberg--Rogers enumeration operators $\Phi_W$, indexed operators $\Psi_e = \Phi_{W_e}$,
monotonicity, compactness, Scott continuity, c.e. preservation, identity and composition,
enumeration reducibility $\le_{\mathrm{e}}$, the upper semilattice with bottom of enumeration
degrees $\mathcal{D}_{\mathrm{e}}$, relativized $\Sigma^0_1$ and $\Delta^0_1$ characterizations on
total characteristic graphs $A^{\pm} = A \oplus A^{\mathrm{c}}$, and the order embedding of set
Turing degrees into $\mathcal{D}_{\mathrm{e}}$.

## Main declarations

- `PaperLib.Set.totalGraph`, `PaperLib.Enumeration.enumOp`, `PaperLib.Enumeration.ceEnumOp`,
  `PaperLib.Enumeration.EnumerationReducible`, `PaperLib.Enumeration.EnumerationEquiv`,
  `PaperLib.Enumeration.EnumerationDegree`: total graphs, operators, reducibility, and degrees.
- `PaperLib.Enumeration.enumOp_mono`, `PaperLib.Enumeration.mem_enumOp_iff_exists_finset`,
  `PaperLib.Enumeration.enumOp_iUnion_of_monotone`,
  `PaperLib.Enumeration.enumOp_stageLimit_eq_iUnion`, `PaperLib.REPred.enumOp`: continuity and
  c.e. closure.
- `PaperLib.Enumeration.enumOpId`, `PaperLib.Enumeration.enumOpComp`, `PaperLib.REPred.enumOpComp`,
  `PaperLib.ManyOneReducible.enumerationReducible`, `PaperLib.OneOneReducible.enumerationReducible`,
  `PaperLib.Enumeration.enumerationReducible_empty_iff`,
  `PaperLib.Enumeration.rePred_iff_forall_enumerationReducible`,
  `PaperLib.REPred.of_enumerationReducible`,
  `PaperLib.Enumeration.turingJoin_enumerationReducible_iff`,
  `PaperLib.Enumeration.bot_lt_compl_diagonalHaltingSet_enumerationDegree`: semilattice and
  non-triviality.
- `PaperLib.Enumeration.isSigma_one_iff_enumerationReducible_totalGraph`,
  `PaperLib.Enumeration.exists_recursiveIn_domain_iff_enumerationReducible_totalGraph`,
  `PaperLib.Enumeration.turingReducible_oracle_iff_isDelta_one`,
  `PaperLib.Enumeration.turingReducible_oracle_iff_enumerationReducible_totalGraph`,
  `PaperLib.Enumeration.oneOneEquiv_totalGraph_turingJoin`,
  `PaperLib.Enumeration.enumerationEquiv_totalGraph_turingJoin`,
  `PaperLib.Enumeration.enumerationEquiv_totalGraph_empty`, `PaperLib.Enumeration.SetTuringDegree`,
  `PaperLib.Enumeration.totalGraphOrderEmbedding`: Friedberg--Rogers Turing embedding.

## References

* Ang Li, *Introenumerability, Autoreducibility, and Randomness*, arXiv:2402.08247 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Encodable Denumerable TauCeti.ArithmeticalHierarchy

namespace Set

/-- The total characteristic graph $A^{\pm} = A \oplus A^{\mathrm{c}}$ of a subset `A ⊆ ℕ`. -/
def totalGraph (A : Set ℕ) : Set ℕ := A.turingJoin Aᶜ

/-- Definitional unfolding of `PaperLib.Set.totalGraph`. -/
theorem totalGraph_def (A : Set ℕ) : totalGraph A = A.turingJoin Aᶜ := (rfl)

/-- Even-index membership in `PaperLib.Set.totalGraph`: `2 * x ∈ Set.totalGraph A` if and only if
`x ∈ A`. -/
@[simp, grind =]
theorem two_mul_mem_totalGraph {A : Set ℕ} {x : ℕ} : 2 * x ∈ totalGraph A ↔ x ∈ A := by
  simp [totalGraph]

/-- Odd-index membership in `PaperLib.Set.totalGraph`: `2 * x + 1 ∈ Set.totalGraph A` if and only if
`x ∉ A`. -/
@[simp, grind =]
theorem two_mul_add_one_mem_totalGraph {A : Set ℕ} {x : ℕ} : 2 * x + 1 ∈ totalGraph A ↔ x ∉ A := by
  simp [totalGraph]

/-- Parity-case membership characterization for `PaperLib.Set.totalGraph`. -/
theorem mem_totalGraph {A : Set ℕ} {n : ℕ} :
    n ∈ totalGraph A ↔ (n.bodd = false ∧ n.div2 ∈ A) ∨ (n.bodd = true ∧ n.div2 ∉ A) := by
  rw [totalGraph, _root_.Set.mem_turingJoin]; cases n.bodd <;> simp

end Set

namespace Enumeration

open TauCeti.Enumeration

/-- The Friedberg--Rogers enumeration operator $\Phi_W : \mathcal{P}(\mathbb{N}) \to
\mathcal{P}(\mathbb{N})$ determined by $W \subseteq \mathbb{N}$. -/
def enumOp (W A : Set ℕ) : Set ℕ :=
  {x | ∃ u, Nat.pair x u ∈ W ∧ (Finset.equivBitIndices u : Set ℕ) ⊆ A}

/-- Definitional unfolding of `PaperLib.Enumeration.enumOp`. -/
theorem enumOp_def (W A : Set ℕ) :
    enumOp W A = {x | ∃ u, Nat.pair x u ∈ W ∧ (Finset.equivBitIndices u : Set ℕ) ⊆ A} := (rfl)

/-- Membership characterization for `PaperLib.Enumeration.enumOp`. -/
@[simp, grind =]
theorem mem_enumOp {W A : Set ℕ} {x : ℕ} :
    x ∈ enumOp W A ↔ ∃ u, Nat.pair x u ∈ W ∧ (Finset.equivBitIndices u : Set ℕ) ⊆ A := Iff.rfl

/-- The `e`-th effective enumeration operator $\Psi_e = \Phi_{W_e}$ indexed by `ceSet`. -/
def ceEnumOp (e : ℕ) (A : Set ℕ) : Set ℕ := enumOp (ceSet e) A

/-- Definitional unfolding of `PaperLib.Enumeration.ceEnumOp`. -/
theorem ceEnumOp_def (e : ℕ) : ceEnumOp e = enumOp (ceSet e) := (rfl)

/-- Evaluation of `ceEnumOp e` at `A ⊆ ℕ`. -/
theorem ceEnumOp_apply (e : ℕ) (A : Set ℕ) : ceEnumOp e A = enumOp (ceSet e) A := (rfl)

/-- Membership characterization for `PaperLib.Enumeration.ceEnumOp`. -/
@[simp, grind =]
theorem mem_ceEnumOp {e : ℕ} {A : Set ℕ} {x : ℕ} :
    x ∈ ceEnumOp e A ↔ ∃ u, Nat.pair x u ∈ ceSet e ∧ (Finset.equivBitIndices u : Set ℕ) ⊆ A :=
  Iff.rfl

/-- `A` is enumeration reducible to `B` ($A \le_{\mathrm{e}} B$) if `enumOp W B = A` for some
computably enumerable set `W ⊆ ℕ`. -/
def EnumerationReducible (A B : Set ℕ) : Prop := ∃ W : Set ℕ, REPred (· ∈ W) ∧ enumOp W B = A

/-- Definitional unfolding of `PaperLib.Enumeration.EnumerationReducible`. -/
theorem enumerationReducible_def (A B : Set ℕ) :
    EnumerationReducible A B = (∃ W : Set ℕ, REPred (· ∈ W) ∧ enumOp W B = A) := (rfl)

/-- `A` is enumeration reducible to `B` if and only if `ceEnumOp e B = A` for some `e ∈ ℕ`. -/
theorem enumerationReducible_iff_exists_ceEnumOp {A B : Set ℕ} :
    EnumerationReducible A B ↔ ∃ e, ceEnumOp e B = A := by
  refine ⟨fun ⟨W, hW, hWB⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨ceSet e, rePred_mem_ceSet e, he⟩⟩
  obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW; exact ⟨e, hWB⟩

/-- `A` and `B` are enumeration equivalent ($A \equiv_{\mathrm{e}} B$) when each is enumeration
reducible to the other. -/
def EnumerationEquiv (A B : Set ℕ) : Prop := EnumerationReducible A B ∧ EnumerationReducible B A

/-- Definitional unfolding of `PaperLib.Enumeration.EnumerationEquiv`. -/
theorem enumerationEquiv_def (A B : Set ℕ) :
    EnumerationEquiv A B = (EnumerationReducible A B ∧ EnumerationReducible B A) := (rfl)

/-- `EnumerationEquiv A B` holds if and only if `EnumerationReducible A B` and
`EnumerationReducible B A`. -/
@[simp, grind =]
theorem enumerationEquiv_iff {A B : Set ℕ} :
    EnumerationEquiv A B ↔ EnumerationReducible A B ∧ EnumerationReducible B A := Iff.rfl

/-- Enumeration operators are monotone in both the clause set `W` and the input set `A`. -/
theorem enumOp_mono {W W' A B : Set ℕ} (hW : W ⊆ W') (hA : A ⊆ B) :
    enumOp W A ⊆ enumOp W' B := fun _ ⟨u, huW, huA⟩ ↦ ⟨u, hW huW, huA.trans hA⟩

/-- The enumeration operator determined by `∅` maps every input set to `∅`. -/
@[simp, grind =]
theorem enumOp_empty_left (A : Set ℕ) : enumOp ∅ A = ∅ := by ext x; simp

/-- Evaluating `enumOp W` on `∅` keeps precisely those `x` with `Nat.pair x 0 ∈ W`. -/
@[grind =]
theorem mem_enumOp_empty_right {W : Set ℕ} {x : ℕ} :
    x ∈ enumOp W ∅ ↔ Nat.pair x 0 ∈ W := by
  rw [mem_enumOp]
  refine ⟨fun ⟨u, huW, hu0⟩ ↦ ?_, fun hx0 ↦ ⟨0, hx0, by simp⟩⟩
  have hempty := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hu0)
  exact (show u = 0 by simpa using congrArg Finset.equivBitIndices.symm hempty) ▸ huW

/-- Compactness of enumeration operators: `x ∈ enumOp W A` if and only if `x ∈ enumOp W F` for some
finite subset `F ⊆ A`. -/
theorem mem_enumOp_iff_exists_finset {W A : Set ℕ} {x : ℕ} :
    x ∈ enumOp W A ↔ ∃ F : Finset ℕ, (F : Set ℕ) ⊆ A ∧ x ∈ enumOp W F :=
  ⟨fun ⟨u, huW, huA⟩ ↦ ⟨Finset.equivBitIndices u, huA, u, huW, Set.Subset.rfl⟩,
    fun ⟨_, hFA, hxF⟩ ↦ enumOp_mono Set.Subset.rfl hFA hxF⟩

/-- Scott continuity of enumeration operators along monotone sequences of sets `S : ℕ → Set ℕ`. -/
theorem enumOp_iUnion_of_monotone {W : Set ℕ} {S : ℕ → Set ℕ} (hS : Monotone S) :
    enumOp W (⋃ s, S s) = ⋃ s, enumOp W (S s) := by
  ext x; simp only [mem_enumOp, Set.mem_iUnion]
  refine ⟨fun ⟨u, huW, huS⟩ ↦ ?_,
    fun ⟨s, u, huW, huS⟩ ↦ ⟨u, huW, huS.trans (Set.subset_iUnion S s)⟩⟩
  obtain ⟨s₀, hs₀⟩ :=
    hS.directed_le.exists_mem_subset_of_finset_subset_biUnion (s := Finset.equivBitIndices u)
      fun z hz ↦ by simpa using huS hz
  exact ⟨s₀, u, huW, hs₀⟩

/-- Scott continuity of enumeration operators along monotone finite-stage sequences
`S : ℕ → Finset ℕ`: `enumOp W (stageLimit S) = ⋃ s, enumOp W (S s)`. -/
theorem enumOp_stageLimit_eq_iUnion {W : Set ℕ} {S : ℕ → Finset ℕ} (hS : Monotone S) :
    enumOp W (stageLimit S) = ⋃ s, enumOp W (S s) :=
  stageLimit_eq_iUnion S ▸ enumOp_iUnion_of_monotone fun _ _ hle ↦ Finset.coe_subset.mpr (hS hle)

end Enumeration

/-- Preservation of computable enumerability: if both `W` and `A` are c.e. subsets of `ℕ`, then
`PaperLib.Enumeration.enumOp W A` is c.e. -/
theorem REPred.enumOp {W A : Set ℕ} (hW : REPred (· ∈ W)) (hA : REPred (· ∈ A)) :
    REPred (· ∈ Enumeration.enumOp W A) := by
  have hpair : REPred fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2 ∈ W :=
    REPred.preimage (Primrec₂.natPair.comp Primrec.fst Primrec.snd).to_comp hW
  have hall : REPred fun p : ℕ × ℕ ↦ ∀ z ∈ p.2.bitIndices, z ∈ A :=
    REPred.forall_mem_list (Primrec.nat_bitIndices.comp Primrec.snd).to_comp
      (REPred.preimage Computable.snd hA)
  refine (REPred.exists_primcodable (hpair.and hall)).of_eq fun x ↦ ?_
  rw [Enumeration.mem_enumOp]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
    simp [Finset.equivBitIndices_apply, Set.subset_def]

namespace Enumeration

/-- Identity clause set $W_{\mathrm{id}} = \{\langle x, 2^x \rangle \mid x \in \mathbb{N}\}$. -/
def enumOpId : Set ℕ := {z | ∃ x, z = Nat.pair x (2 ^ x)}

/-- Definitional unfolding of `PaperLib.Enumeration.enumOpId`. -/
theorem enumOpId_def : enumOpId = {z | ∃ x, z = Nat.pair x (2 ^ x)} := (rfl)

/-- Membership in `enumOpId`: `z ∈ enumOpId` if and only if `z.unpair.2 = 2 ^ z.unpair.1`. -/
@[simp, grind =]
theorem mem_enumOpId {z : ℕ} : z ∈ enumOpId ↔ z.unpair.2 = 2 ^ z.unpair.1 := by
  rw [enumOpId_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, h⟩ ↦ by subst h; simp, fun hz ↦ ⟨z.unpair.1, by rw [← hz, Nat.pair_unpair]⟩⟩

/-- Membership in `enumOpId` is primitive recursive. -/
theorem primrecPred_mem_enumOpId : PrimrecPred (· ∈ enumOpId) :=
  (Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.unpair))).of_eq
    fun _ ↦ mem_enumOpId.symm

/-- Membership in `enumOpId` is computable. -/
theorem computablePred_mem_enumOpId : ComputablePred (· ∈ enumOpId) :=
  primrecPred_mem_enumOpId.computablePred

/-- Membership in `enumOpId` is computably enumerable. -/
theorem rePred_mem_enumOpId : REPred (· ∈ enumOpId) := computablePred_mem_enumOpId.to_re

/-- The enumeration operator determined by `enumOpId` acts as the identity on `Set ℕ`. -/
@[simp, grind =]
theorem enumOp_enumOpId (A : Set ℕ) : enumOp enumOpId A = A := by
  ext x
  have hsingle : Finset.equivBitIndices (2 ^ x) = {x} := by ext y; simp
  simp only [mem_enumOp, mem_enumOpId, Nat.unpair_pair]
  exact ⟨fun ⟨_, rfl, hu⟩ ↦ by simpa [hsingle] using hu,
    fun hx ↦ ⟨2 ^ x, rfl, by simpa [hsingle] using hx⟩⟩

/-- Composition clause set $W_2 \circ_{\mathrm{e}} W_1 := \{z \in \mathbb{N} \mid \pi_1(z) \in
\Phi_{W_2}(\Phi_{W_1}(D_{\pi_2(z)}))\}$ representing composition of enumeration operators. -/
def enumOpComp (W₂ W₁ : Set ℕ) : Set ℕ :=
  {z | z.unpair.1 ∈ enumOp W₂ (enumOp W₁ (Finset.equivBitIndices z.unpair.2))}

/-- Definitional unfolding of `PaperLib.Enumeration.enumOpComp`. -/
theorem enumOpComp_def (W₂ W₁ : Set ℕ) :
    enumOpComp W₂ W₁ =
      {z | z.unpair.1 ∈ enumOp W₂ (enumOp W₁ (Finset.equivBitIndices z.unpair.2))} := (rfl)

/-- Membership characterization for `PaperLib.Enumeration.enumOpComp`. -/
@[simp, grind =]
theorem mem_enumOpComp {W₂ W₁ : Set ℕ} {z : ℕ} :
    z ∈ enumOpComp W₂ W₁ ↔
      z.unpair.1 ∈ enumOp W₂ (enumOp W₁ (Finset.equivBitIndices z.unpair.2)) := Iff.rfl

/-- Paired membership characterization for `PaperLib.Enumeration.enumOpComp`:
`Nat.pair x w ∈ enumOpComp W₂ W₁` if and only if
`x ∈ enumOp W₂ (enumOp W₁ (Finset.equivBitIndices w))`. -/
@[grind =]
theorem pair_mem_enumOpComp {W₂ W₁ : Set ℕ} {x w : ℕ} :
    Nat.pair x w ∈ enumOpComp W₂ W₁ ↔
      x ∈ enumOp W₂ (enumOp W₁ (Finset.equivBitIndices w)) := by
  rw [mem_enumOpComp, Nat.unpair_pair]

/-- `enumOp (enumOpComp W₂ W₁)` equals the composition of `enumOp W₂` and `enumOp W₁`. -/
@[simp, grind =]
theorem enumOp_enumOpComp (W₂ W₁ A : Set ℕ) :
    enumOp (enumOpComp W₂ W₁) A = enumOp W₂ (enumOp W₁ A) := by
  classical
  ext x
  refine ⟨fun ⟨w, hw_comp, hwA⟩ ↦
    enumOp_mono Set.Subset.rfl (enumOp_mono Set.Subset.rfl hwA) (pair_mem_enumOpComp.mp hw_comp),
    fun ⟨u, huW₂, hu_sub⟩ ↦ ?_⟩
  choose E hEA hyE using fun y : Finset.equivBitIndices u ↦
    mem_enumOp_iff_exists_finset.mp (hu_sub y.property)
  let F : Finset ℕ := (Finset.equivBitIndices u).attach.biUnion E
  have hFA : (F : Set ℕ) ⊆ A := fun z hz ↦ by
    rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hz; obtain ⟨y, -, hzE⟩ := hz; exact hEA y hzE
  let w : ℕ := Finset.equivBitIndices.symm F
  have hwF : Finset.equivBitIndices w = F := Finset.equivBitIndices.apply_symm_apply F
  refine ⟨w, pair_mem_enumOpComp.mpr ⟨u, huW₂, fun y hy ↦ ?_⟩, by simpa [hwF] using hFA⟩
  refine enumOp_mono Set.Subset.rfl ?_ (hyE ⟨y, hy⟩)
  rw [hwF]; exact Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem E (Finset.mem_attach _ _))

end Enumeration

/-- If `W₂` and `W₁` are computably enumerable, then their operator composition
`PaperLib.Enumeration.enumOpComp W₂ W₁` is computably enumerable. -/
theorem REPred.enumOpComp {W₂ W₁ : Set ℕ} (hW₂ : REPred (· ∈ W₂)) (hW₁ : REPred (· ∈ W₁)) :
    REPred (· ∈ Enumeration.enumOpComp W₂ W₁) := by
  have hrel : PrimrecRel fun (a : ℕ) (q : ((ℕ × ℕ) × ℕ) × ℕ) ↦
      a ∈ Finset.equivBitIndices q.1.1.1.unpair.2 :=
    Primrec.mem_equivBitIndices.comp
      (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))) Primrec.fst
  have hsub : PrimrecPred fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      (Finset.equivBitIndices q.2 : Set ℕ) ⊆
        (Finset.equivBitIndices q.1.1.1.unpair.2 : Set ℕ) :=
    (hrel.forall_mem_list.comp (Primrec.nat_bitIndices.comp Primrec.snd) Primrec.id).of_eq
      fun _ ↦ by simp [Finset.equivBitIndices_apply, Set.subset_def]
  have hinner_mat : REPred fun q : ((ℕ × ℕ) × ℕ) × ℕ ↦
      Nat.pair q.1.2 q.2 ∈ W₁ ∧
        (Finset.equivBitIndices q.2 : Set ℕ) ⊆
          (Finset.equivBitIndices q.1.1.1.unpair.2 : Set ℕ) :=
    (REPred.preimage
      (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp hW₁).and
      hsub.computablePred.to_re
  have hall : REPred fun r : ℕ × ℕ ↦
      ∀ y ∈ r.2.bitIndices,
        y ∈ Enumeration.enumOp W₁ (Finset.equivBitIndices r.1.unpair.2) :=
    REPred.forall_mem_list (Primrec.nat_bitIndices.comp Primrec.snd).to_comp
      ((REPred.exists_primcodable hinner_mat).of_eq fun _ ↦ Iff.rfl)
  have hout : REPred fun r : ℕ × ℕ ↦ Nat.pair r.1.unpair.1 r.2 ∈ W₂ :=
    REPred.preimage
      (Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
        Primrec.snd).to_comp hW₂
  refine (REPred.exists_primcodable (hout.and hall)).of_eq fun z ↦ ?_
  rw [Enumeration.mem_enumOpComp, Enumeration.mem_enumOp]
  exact exists_congr fun u ↦ and_congr_right fun _ ↦ by
    simp [Finset.equivBitIndices_apply, Set.subset_def]

namespace Enumeration

/-- Enumeration reducibility is reflexive. -/
@[refl]
protected theorem EnumerationReducible.refl (A : Set ℕ) : EnumerationReducible A A :=
  ⟨enumOpId, rePred_mem_enumOpId, enumOp_enumOpId A⟩

/-- Implicit-argument reflexivity of `EnumerationReducible`. -/
protected theorem EnumerationReducible.rfl {A : Set ℕ} : EnumerationReducible A A := .refl A

/-- Enumeration reducibility is transitive. -/
@[trans]
theorem EnumerationReducible.trans {A B C : Set ℕ} (hAB : EnumerationReducible A B)
    (hBC : EnumerationReducible B C) : EnumerationReducible A C := by
  obtain ⟨W₂, hW₂, rfl⟩ := hAB; obtain ⟨W₁, hW₁, rfl⟩ := hBC
  exact ⟨enumOpComp W₂ W₁, REPred.enumOpComp hW₂ hW₁, enumOp_enumOpComp W₂ W₁ C⟩

/-- `Std.Refl` instance for `EnumerationReducible`. -/
instance instReflEnumerationReducible : Std.Refl EnumerationReducible where
  refl := EnumerationReducible.refl

/-- `IsTrans` instance for `EnumerationReducible`. -/
instance instIsTransEnumerationReducible : IsTrans (Set ℕ) EnumerationReducible where
  trans _ _ _ := EnumerationReducible.trans

/-- `IsPreorder` instance for `EnumerationReducible` on `Set ℕ`. -/
instance instIsPreorderEnumerationReducible : IsPreorder (Set ℕ) EnumerationReducible where

/-- Enumeration equivalence is reflexive. -/
@[refl]
protected theorem EnumerationEquiv.refl (A : Set ℕ) : EnumerationEquiv A A := ⟨.refl A, .refl A⟩

/-- Enumeration equivalence is symmetric. -/
@[symm]
theorem EnumerationEquiv.symm {A B : Set ℕ} (h : EnumerationEquiv A B) : EnumerationEquiv B A :=
  ⟨h.2, h.1⟩

/-- Enumeration equivalence is transitive. -/
@[trans]
theorem EnumerationEquiv.trans {A B C : Set ℕ} (hAB : EnumerationEquiv A B)
    (hBC : EnumerationEquiv B C) : EnumerationEquiv A C :=
  ⟨hAB.1.trans hBC.1, hBC.2.trans hAB.2⟩

/-- `EnumerationEquiv` is an equivalence relation on `Set ℕ`. -/
theorem EnumerationEquiv.equivalence : Equivalence EnumerationEquiv :=
  ⟨EnumerationEquiv.refl, @EnumerationEquiv.symm, @EnumerationEquiv.trans⟩

end Enumeration

/-- Many-one reducibility between subsets of `ℕ` implies enumeration reducibility. -/
theorem ManyOneReducible.enumerationReducible {A B : Set ℕ}
    (h : ManyOneReducible (· ∈ A) (· ∈ B)) :
    Enumeration.EnumerationReducible A B := by
  obtain ⟨f, hf, hAB⟩ := h
  let g : ℕ → ℕ := fun x ↦ 2 ^ f x
  have hg : Computable g := Primrec.nat_pow.to_comp.comp (Computable.const 2) hf
  let W : Set ℕ := {z | g z.unpair.1 = z.unpair.2}
  have hW : REPred (· ∈ W) :=
    (REPred.preimage Computable.unpair (computable_iff_rePred_graph.mp hg)).of_eq fun _ ↦ Iff.rfl
  refine ⟨W, hW, Set.ext fun x ↦ ?_⟩
  have hsingle : Finset.equivBitIndices (2 ^ f x) = {f x} := by ext y; simp
  have hxAB : x ∈ A ↔ f x ∈ B := hAB x
  rw [Enumeration.mem_enumOp, hxAB]
  exact ⟨fun ⟨u, huW, huB⟩ ↦ by
      have hu : 2 ^ f x = u := by simpa [W, g] using huW
      subst hu; simpa [hsingle] using huB,
    fun hfx ↦ ⟨2 ^ f x, by simp [W, g], by simpa [hsingle] using hfx⟩⟩

/-- One-one reducibility between subsets of `ℕ` implies enumeration reducibility. -/
theorem OneOneReducible.enumerationReducible {A B : Set ℕ}
    (h : OneOneReducible (· ∈ A) (· ∈ B)) :
    Enumeration.EnumerationReducible A B :=
  ManyOneReducible.enumerationReducible h.to_many_one

/-- Downward closure of computably enumerable sets under enumeration reducibility. -/
theorem REPred.of_enumerationReducible {A B : Set ℕ}
    (hAB : Enumeration.EnumerationReducible A B) (hB : REPred (· ∈ B)) :
    REPred (· ∈ A) := by
  obtain ⟨W, hW, rfl⟩ := hAB; exact REPred.enumOp hW hB

namespace Enumeration

private lemma rePred_pair_zero_left {A : Set ℕ} (hA : REPred (· ∈ A)) :
    REPred (· ∈ ({z : ℕ | z.unpair.2 = 0 ∧ z.unpair.1 ∈ A} : Set ℕ)) :=
  ((Primrec.eq.comp (Primrec.snd.comp Primrec.unpair)
    (Primrec.const 0)).computablePred.to_re).and
    (REPred.preimage (Primrec.fst.comp Primrec.unpair).to_comp hA)

/-- A subset `A ⊆ ℕ` is enumeration reducible to `∅` if and only if `A` is computably enumerable. -/
theorem enumerationReducible_empty_iff {A : Set ℕ} :
    EnumerationReducible A ∅ ↔ REPred (· ∈ A) :=
  ⟨fun hA ↦ REPred.of_enumerationReducible hA REPred.empty,
    fun hA ↦ ⟨{z | z.unpair.2 = 0 ∧ z.unpair.1 ∈ A}, rePred_pair_zero_left hA,
      Set.ext fun x ↦ by simp⟩⟩

/-- A subset `A ⊆ ℕ` is computably enumerable if and only if `A` is enumeration reducible to every
subset `X ⊆ ℕ`. -/
theorem rePred_iff_forall_enumerationReducible {A : Set ℕ} :
    REPred (· ∈ A) ↔ ∀ X : Set ℕ, EnumerationReducible A X := by
  refine ⟨fun hA X ↦ ?_, fun hall ↦ enumerationReducible_empty_iff.mp (hall ∅)⟩
  refine ⟨{z | z.unpair.2 = 0 ∧ z.unpair.1 ∈ A}, rePred_pair_zero_left hA, Set.ext fun x ↦ ?_⟩
  rw [mem_enumOp]
  constructor
  · rintro ⟨_, ⟨-, hxA⟩, -⟩; simpa using hxA
  · intro hxA; exact ⟨0, by simp [hxA], by simp⟩

/-- Every subset `A` is enumeration reducible to its parity join `A.turingJoin B`. -/
theorem enumerationReducible_turingJoin_left (A B : Set ℕ) :
    EnumerationReducible A (A.turingJoin B) :=
  ManyOneReducible.enumerationReducible ⟨(2 * ·), Primrec.nat_double.to_comp, fun _ ↦ by simp⟩

/-- Every subset `B` is enumeration reducible to the parity join `A.turingJoin B`. -/
theorem enumerationReducible_turingJoin_right (A B : Set ℕ) :
    EnumerationReducible B (A.turingJoin B) :=
  ManyOneReducible.enumerationReducible
    ⟨(2 * · + 1), Primrec.nat_double_succ.to_comp, fun _ ↦ by simp⟩

/-- If `A` and `B` are both enumeration reducible to `C`, then their parity join `A.turingJoin B`
is enumeration reducible to `C`. -/
theorem turingJoin_enumerationReducible {A B C : Set ℕ}
    (hA : EnumerationReducible A C) (hB : EnumerationReducible B C) :
    EnumerationReducible (A.turingJoin B) C := by
  obtain ⟨W₀, hW₀, rfl⟩ := hA; obtain ⟨W₁, hW₁, rfl⟩ := hB
  let W : Set ℕ :=
    {z | (z.unpair.1.bodd = false ∧ Nat.pair z.unpair.1.div2 z.unpair.2 ∈ W₀) ∨
      (z.unpair.1.bodd = true ∧ Nat.pair z.unpair.1.div2 z.unpair.2 ∈ W₁)}
  have hhalf_pair : Primrec fun z : ℕ ↦ Nat.pair z.unpair.1.div2 z.unpair.2 :=
    Primrec₂.natPair.comp (Primrec.nat_div2.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.snd.comp Primrec.unpair)
  have heven : REPred fun z : ℕ ↦
      z.unpair.1.bodd = false ∧ Nat.pair z.unpair.1.div2 z.unpair.2 ∈ W₀ :=
    ((Primrec.eq.comp (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const false)).computablePred.to_re).and (REPred.preimage hhalf_pair.to_comp hW₀)
  have hodd : REPred fun z : ℕ ↦
      z.unpair.1.bodd = true ∧ Nat.pair z.unpair.1.div2 z.unpair.2 ∈ W₁ :=
    ((Primrec.eq.comp (Primrec.nat_bodd.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.const true)).computablePred.to_re).and (REPred.preimage hhalf_pair.to_comp hW₁)
  refine ⟨W, heven.or hodd, Set.ext fun n ↦ ?_⟩
  rw [mem_enumOp, Set.mem_turingJoin]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [W, Nat.div2_val]
  · simp [W, Nat.div2_val, Nat.bodd_mul, Nat.mul_add_div]

/-- Least-upper-bound characterization of parity join for enumeration reducibility:
`A.turingJoin B` reduces to `C` if and only if both `A` and `B` reduce to `C`. -/
theorem turingJoin_enumerationReducible_iff {A B C : Set ℕ} :
    EnumerationReducible (A.turingJoin B) C ↔
      EnumerationReducible A C ∧ EnumerationReducible B C :=
  ⟨fun h ↦ ⟨(enumerationReducible_turingJoin_left A B).trans h,
    (enumerationReducible_turingJoin_right A B).trans h⟩,
    fun ⟨hA, hB⟩ ↦ turingJoin_enumerationReducible hA hB⟩

/-- Parity join is monotone in both arguments with respect to `EnumerationReducible`. -/
theorem EnumerationReducible.turingJoin {A A' B B' : Set ℕ}
    (hA : EnumerationReducible A A') (hB : EnumerationReducible B B') :
    EnumerationReducible (A.turingJoin B) (A'.turingJoin B') :=
  turingJoin_enumerationReducible
    (hA.trans (enumerationReducible_turingJoin_left A' B'))
    (hB.trans (enumerationReducible_turingJoin_right A' B'))

/-- Parity join respects `EnumerationEquiv` in both arguments. -/
theorem EnumerationEquiv.turingJoin {A A' B B' : Set ℕ}
    (hA : EnumerationEquiv A A') (hB : EnumerationEquiv B B') :
    EnumerationEquiv (A.turingJoin B) (A'.turingJoin B') :=
  ⟨hA.1.turingJoin hB.1, hA.2.turingJoin hB.2⟩

/-- Poset of enumeration degrees $\mathcal{D}_{\mathrm{e}}$ modulo `EnumerationEquiv`. -/
abbrev EnumerationDegree : Type := Antisymmetrization (Set ℕ) EnumerationReducible

/-- Canonical partial order on `EnumerationDegree` induced by `EnumerationReducible`. -/
instance instPartialOrderEnumerationDegree : PartialOrder EnumerationDegree where
  le := Quotient.lift₂ (s₁ := AntisymmRel.setoid _ EnumerationReducible)
    (s₂ := AntisymmRel.setoid _ EnumerationReducible) EnumerationReducible
    fun _ _ _ _ h₁ h₂ ↦ propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1),
      fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  lt := Quotient.lift₂ (s₁ := AntisymmRel.setoid _ EnumerationReducible)
    (s₂ := AntisymmRel.setoid _ EnumerationReducible)
    (fun A B ↦ EnumerationReducible A B ∧ ¬ EnumerationReducible B A) fun _ _ _ _ h₁ h₂ ↦ propext
      ⟨fun h ↦ ⟨h₁.2.trans (h.1.trans h₂.1), fun hg ↦ h.2 (h₂.1.trans (hg.trans h₁.2))⟩,
        fun h ↦ ⟨h₁.1.trans (h.1.trans h₂.2), fun hg ↦ h.2 (h₂.2.trans (hg.trans h₁.1))⟩⟩
  le_refl a := Quotient.inductionOn a EnumerationReducible.refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ EnumerationReducible.trans
  lt_iff_le_not_ge a b := Quotient.inductionOn₂ a b fun _ _ ↦ Iff.rfl
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ hab hba ↦
    Quotient.sound (s := AntisymmRel.setoid _ EnumerationReducible) ⟨hab, hba⟩

/-- Order on `EnumerationDegree` representatives coincides with `EnumerationReducible`. -/
@[simp, grind =]
theorem enumerationDegree_le_iff {A B : Set ℕ} :
    toAntisymmetrization EnumerationReducible A ≤ toAntisymmetrization EnumerationReducible B ↔
      EnumerationReducible A B := Iff.rfl

/-- Strict order on `EnumerationDegree` representatives coincides with strict
`EnumerationReducible`. -/
@[simp, grind =]
theorem enumerationDegree_lt_iff {A B : Set ℕ} :
    toAntisymmetrization EnumerationReducible A < toAntisymmetrization EnumerationReducible B ↔
      EnumerationReducible A B ∧ ¬ EnumerationReducible B A := Iff.rfl

/-- Equality of `EnumerationDegree` representatives coincides with `EnumerationEquiv`. -/
theorem enumerationDegree_eq_iff {A B : Set ℕ} :
    toAntisymmetrization EnumerationReducible A = toAntisymmetrization EnumerationReducible B ↔
      EnumerationEquiv A B :=
  toAntisymmetrization_eq EnumerationReducible A B

/-- Upper-semilattice structure on `EnumerationDegree` with supremum induced by `Set.turingJoin`. -/
instance instSemilatticeSupEnumerationDegree : SemilatticeSup EnumerationDegree where
  sup := Quotient.map₂ (sa := AntisymmRel.setoid (Set ℕ) EnumerationReducible)
    (sb := AntisymmRel.setoid (Set ℕ) EnumerationReducible)
    (sc := AntisymmRel.setoid (Set ℕ) EnumerationReducible) Set.turingJoin
    fun _ _ hA _ _ hB ↦ ⟨hA.1.turingJoin hB.1, hA.2.turingJoin hB.2⟩
  le_sup_left a b := Quotient.inductionOn₂ a b enumerationReducible_turingJoin_left
  le_sup_right a b := Quotient.inductionOn₂ a b enumerationReducible_turingJoin_right
  sup_le a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ turingJoin_enumerationReducible

/-- Binary supremum on `EnumerationDegree` representatives is given by `Set.turingJoin`. -/
@[simp, grind =]
theorem toAntisymmetrization_enumerationReducible_sup (A B : Set ℕ) :
    toAntisymmetrization EnumerationReducible A ⊔ toAntisymmetrization EnumerationReducible B =
      toAntisymmetrization EnumerationReducible (A.turingJoin B) := (rfl)

/-- Least element $\mathbf{0}_{\mathrm{e}} = [\emptyset]_{\mathrm{e}}$ of `EnumerationDegree`. -/
instance instOrderBotEnumerationDegree : OrderBot EnumerationDegree where
  bot := toAntisymmetrization EnumerationReducible ∅
  bot_le a := Quotient.inductionOn a fun A ↦
    (rePred_iff_forall_enumerationReducible.mp REPred.empty) A

/-- Definitional unfolding of `(⊥ : EnumerationDegree)`. -/
theorem bot_enumerationDegree_eq :
    (⊥ : EnumerationDegree) = toAntisymmetrization EnumerationReducible ∅ := (rfl)

/-- Negative witness: `Nat.Partrec.diagonalHaltingSetᶜ` is not enumeration reducible to `∅`. -/
theorem not_enumerationReducible_compl_diagonalHaltingSet_empty :
    ¬ EnumerationReducible _root_.Nat.Partrec.diagonalHaltingSetᶜ ∅ :=
  fun h ↦ Nat.Partrec.not_rePred_compl_diagonalHaltingSet (enumerationReducible_empty_iff.mp h)

/-- Negative witness: `Nat.Partrec.diagonalHaltingSetᶜ` is not enumeration equivalent to `∅`. -/
theorem not_enumerationEquiv_compl_diagonalHaltingSet_empty :
    ¬ EnumerationEquiv _root_.Nat.Partrec.diagonalHaltingSetᶜ ∅ :=
  fun h ↦ not_enumerationReducible_compl_diagonalHaltingSet_empty h.1

/-- Strict inequality $\mathbf{0}_{\mathrm{e}} < [K^{\mathrm{c}}]_{\mathrm{e}}$. -/
theorem bot_lt_compl_diagonalHaltingSet_enumerationDegree :
    (⊥ : EnumerationDegree) <
      toAntisymmetrization EnumerationReducible _root_.Nat.Partrec.diagonalHaltingSetᶜ := by
  rw [bot_enumerationDegree_eq, enumerationDegree_lt_iff]
  exact ⟨(rePred_iff_forall_enumerationReducible.mp REPred.empty)
      _root_.Nat.Partrec.diagonalHaltingSetᶜ,
    not_enumerationReducible_compl_diagonalHaltingSet_empty⟩

/-- The poset of enumeration degrees is nontrivial. -/
instance instNontrivialEnumerationDegree : Nontrivial EnumerationDegree :=
  ⟨⟨⊥, toAntisymmetrization EnumerationReducible _root_.Nat.Partrec.diagonalHaltingSetᶜ,
    bot_lt_compl_diagonalHaltingSet_enumerationDegree.ne⟩⟩

section FriedbergRogers

open TauCeti.Oracle.Single

private def oracleSegCode (l : List ℕ) : ℕ :=
  Finset.equivBitIndices.symm
    (((List.range l.length).map fun z ↦ if l[z]? = some 0 then 2 * z + 1 else 2 * z).toFinset)

private lemma primrec_oracleSegCode : Primrec oracleSegCode :=
  Primrec.equivBitIndices_symm_toFinset.comp <|
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (Primrec.ite (Primrec.eq.comp Primrec.list_getElem? (Primrec.const (some 0)))
        (Primrec.nat_double_succ.comp Primrec.snd)
        (Primrec.nat_double.comp Primrec.snd)).to₂

private lemma equivBitIndices_oracleSegCode_subset_iff {l : List ℕ} {B : Set ℕ}
    (hbin : ∀ y ∈ l, y = 0 ∨ y = 1) :
    (Finset.equivBitIndices (oracleSegCode l) : Set ℕ) ⊆ Set.totalGraph B ↔
      ∀ z < l.length, l[z]? = some (B.indicator (1 : ℕ → ℕ) z) := by
  simp only [oracleSegCode, Finset.equivBitIndices.apply_symm_apply, Set.subset_def,
    Finset.mem_coe, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · intro hsub z hz
    have hmem : (if l[z]? = some 0 then 2 * z + 1 else 2 * z) ∈ Set.totalGraph B :=
      hsub _ ⟨z, hz, rfl⟩
    rw [List.getElem?_eq_getElem hz] at hmem ⊢
    rcases hbin l[z] (List.getElem_mem hz) with h0 | h1
    · rw [h0] at hmem ⊢
      simp only [↓reduceIte, Set.two_mul_add_one_mem_totalGraph] at hmem; simp [hmem]
    · rw [h1] at hmem ⊢
      simp only [Option.some.injEq, one_ne_zero, ↓reduceIte, Set.two_mul_mem_totalGraph] at hmem
      simp [hmem]
  · rintro hall _ ⟨z, hz, rfl⟩
    have hz_eq := hall z hz
    by_cases hzB : z ∈ B <;> simp [hz_eq, hzB]

private lemma sigma_one_imp_enumerationReducible_totalGraph {A B : Set ℕ}
    (hA : IsSigma B 1 (· ∈ A)) : EnumerationReducible A (Set.totalGraph B) := by
  obtain ⟨c, hc⟩ := isSigma_one_iff_exists_code.mp hA
  let W : Set ℕ :=
    {p | ∃ l : List ℕ, (∀ y ∈ l, y = 0 ∨ y = 1) ∧
      (Code.evaln (fun z ↦ l[z]?) l.length c p.unpair.1).isSome ∧ p.unpair.2 = oracleSegCode l}
  have hy : PrimrecRel fun (y : ℕ) (_ : List ℕ) ↦ y = 0 ∨ y = 1 :=
    (Primrec.eq.comp Primrec.fst (Primrec.const 0)).primrecRel.or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1)).primrecRel
  have hbin : PrimrecPred fun l : List ℕ ↦ ∀ y ∈ l, y = 0 ∨ y = 1 :=
    hy.forall_mem_list.comp Primrec.id Primrec.id
  have hargs : Primrec fun p : ℕ × List ℕ ↦ (p.2, p.2.length, c, p.1.unpair.1) :=
    Primrec.snd.pair ((Primrec.list_length.comp Primrec.snd).pair
      ((Primrec.const c).pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
  have hrun : PrimrecPred fun p : ℕ × List ℕ ↦
      (Code.evaln (fun z ↦ p.2[z]?) p.2.length c p.1.unpair.1).isSome :=
    (Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln_list.comp hargs))
      (Primrec.const true)).of_eq fun _ ↦ by simp
  have hcode : PrimrecPred fun p : ℕ × List ℕ ↦ p.1.unpair.2 = oracleSegCode p.2 :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
      (primrec_oracleSegCode.comp Primrec.snd)
  have hW : REPred (· ∈ W) :=
    REPred.exists_primcodable (((hbin.comp Primrec.snd).and (hrun.and hcode)).computablePred.to_re)
  refine ⟨W, hW, Set.ext fun x ↦ ?_⟩
  let indB : ℕ → ℕ := B.indicator (1 : ℕ → ℕ)
  have hO : B.oracle = (indB : ℕ →. ℕ) := funext fun z ↦ by simp [indB]
  rw [mem_enumOp, hc x, encode_nat, hO, Part.dom_iff_mem]
  simp only [Code.mem_eval_iff_exists_evaln_range_map]
  constructor
  · rintro ⟨u, ⟨l, hl_bin, hl_some, hu⟩, hsub⟩
    simp only [Nat.unpair_pair] at hl_some hu; subst hu
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hl_some
    have heq_seg := (equivBitIndices_oracleSegCode_subset_iff hl_bin).mp hsub
    refine ⟨d.output, l.length, d, Code.evaln_eq_some_of_eqOn hd fun z hz ↦ ?_, rfl⟩
    have hlt : z < l.length := (Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd)
    rw [heq_seg z hlt]; simp [indB, hlt]
  · rintro ⟨_, k, d, hd, -⟩
    let l : List ℕ := (List.range k).map indB
    have hl_len : l.length = k := by simp [l]
    have hl_bin : ∀ v ∈ l, v = 0 ∨ v = 1 := fun v hv ↦ by
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hv; by_cases hzB : z ∈ B <;> simp [indB, hzB]
    refine ⟨oracleSegCode l, ⟨l, hl_bin, ?_, by simp⟩, ?_⟩
    · simp only [Nat.unpair_pair, hl_len]; exact Option.isSome_iff_exists.mpr ⟨d, hd⟩
    · refine (equivBitIndices_oracleSegCode_subset_iff hl_bin).mpr fun z hz ↦ ?_
      rw [hl_len] at hz; simp [l, indB, hz]

private noncomputable def clauseOk (B : Set ℕ) (u : ℕ) : Bool :=
  @decide ((Finset.equivBitIndices u : Set ℕ) ⊆ Set.totalGraph B) (Classical.propDecidable _)

private lemma clauseOk_eq_true_iff {B : Set ℕ} {u : ℕ} :
    clauseOk B u = true ↔ (Finset.equivBitIndices u : Set ℕ) ⊆ Set.totalGraph B :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma natRecursiveIn_clauseOk (B : Set ℕ) :
    Nat.RecursiveIn {B.oracle} fun u : ℕ ↦ Part.some (cond (clauseOk B u) 1 0) := by
  classical
  have hind : Nat.RecursiveIn {B.oracle} fun p : ℕ ↦ B.oracle p.unpair.2.div2 :=
    (Nat.RecursiveIn.oracle _ rfl).comp_primrec
      (Primrec.nat_iff.mp (Primrec.nat_div2.comp (Primrec.snd.comp Primrec.unpair)))
  have hu : Primrec fun q : ℕ ↦ q.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hz : Primrec fun q : ℕ ↦ q.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))
  have hv : Primrec fun q : ℕ ↦ q.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hmat : Nat.Primrec fun q : ℕ ↦
      if q.unpair.1.unpair.2 < q.unpair.1.unpair.1 then
        if q.unpair.1.unpair.1.testBit q.unpair.1.unpair.2 then
          if q.unpair.1.unpair.2.bodd then 1 - q.unpair.2 else q.unpair.2
        else 1
      else 0 := Primrec.nat_iff.mp <|
    Primrec.ite (Primrec.nat_lt.comp hz hu)
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_testBit.comp hu hz) (Primrec.const true))
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_bodd.comp hz) (Primrec.const true))
          (Primrec.nat_sub.comp (Primrec.const 1) hv) hv) (Primrec.const 1))
      (Primrec.const 0)
  have heq : Nat.Primrec fun s : ℕ ↦ if s.unpair.1 = s.unpair.2 then 1 else 0 :=
    Primrec.nat_iff.mp <| Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
      (Primrec.const 1) (Primrec.const 0)
  let P (u z : ℕ) : Prop := z < u ∧ (u.testBit z = true → z ∈ Set.totalGraph B)
  have hbody : Nat.RecursiveIn {B.oracle} fun p : ℕ ↦
      Part.some (if P p.unpair.1 p.unpair.2 then 1 else 0) := by
    refine ((Nat.Primrec.id.recursiveIn.pair hind).map_primrec hmat).of_eq fun p ↦ ?_
    simp only [Seq.seq, id_eq, Part.coe_some, Part.map_eq_map, Part.map_some, Set.oracle_apply,
      Part.bind_some, Nat.unpair_pair, P]
    congr 1
    by_cases hlt : p.unpair.2 < p.unpair.1
    · cases hbit : p.unpair.1.testBit p.unpair.2
      · simp [hlt]
      · rw [Set.mem_totalGraph]
        cases hbodd : p.unpair.2.bodd <;> by_cases hzB : p.unpair.2.div2 ∈ B <;> simp [hlt, hzB]
    · simp [hlt]
  have hfind : Nat.RecursiveIn {B.oracle} fun u : ℕ ↦
      Nat.rfind fun z ↦ Part.some (decide (¬ P u z)) :=
    hbody.rfind.of_eq fun u ↦ by
      congr 1; funext z; simp only [Nat.unpair_pair]; by_cases hp : P u z <;> simp [hp]
  refine ((Nat.Primrec.id.recursiveIn.pair hfind).map_primrec heq).of_eq fun u ↦ ?_
  have hdom : (Nat.rfind fun z ↦ Part.some (decide (¬ P u z))).Dom :=
    Nat.rfind_dom.mpr ⟨u, by simp [P], fun _ ↦ trivial⟩
  obtain ⟨z₀, hz₀⟩ := Part.dom_iff_mem.mp hdom
  have hnot : ¬ P u z₀ := of_decide_eq_true (Part.mem_some_iff.mp (Nat.rfind_spec hz₀)).symm
  have hmin : ∀ m < z₀, P u m := fun m hm ↦
    not_not.mp (of_decide_eq_false (Part.mem_some_iff.mp (Nat.rfind_min hz₀ hm)).symm)
  have hz_le : z₀ ≤ u := not_lt.mp fun hgt ↦ (hmin u hgt).1.ne rfl
  have hsub_iff : clauseOk B u = true ↔ u = z₀ := by
    rw [clauseOk_eq_true_iff]
    refine ⟨fun hsub ↦ ?_, fun hu_eq z hz ↦ ?_⟩
    · by_contra hne
      exact hnot ⟨Nat.lt_of_le_of_ne hz_le (Ne.symm hne), fun hbit ↦ hsub (by simpa using hbit)⟩
    · subst hu_eq
      have hbit : u.testBit z = true := by simpa using hz
      exact (hmin z (z.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hbit))).2 hbit
  simp only [Seq.seq, Part.eq_some_iff.mpr hz₀, id_eq, Part.coe_some, Part.map_eq_map,
    Part.map_some, Part.bind_some, Nat.unpair_pair]
  congr 1
  cases hcl : clauseOk B u <;> simp_all

private lemma enumerationReducible_totalGraph_imp_sigma_one {A B : Set ℕ}
    (hAB : EnumerationReducible A (Set.totalGraph B)) : IsSigma B 1 (· ∈ A) := by
  obtain ⟨W, hW, rfl⟩ := hAB; obtain ⟨e, rfl⟩ := rePred_iff_exists_ceSet_eq.mp hW
  have hdom : Nat.Primrec fun n : ℕ ↦
      cond (_root_.Nat.Partrec.Code.evaln n.unpair.2.unpair.2 (ofNat _root_.Nat.Partrec.Code e)
        (Nat.pair n.unpair.1 n.unpair.2.unpair.1)).isSome 1 0 :=
    Primrec.nat_iff.mp <| Primrec.cond
      (_root_.Nat.Partrec.Code.primrec₂_evaln_isSome.comp
        ((Primrec.const (ofNat _root_.Nat.Partrec.Code e)).pair
          (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))))
      (Primrec.const 1) (Primrec.const 0)
  have hall : Nat.RecursiveIn {B.oracle} fun n : ℕ ↦
      Part.some (cond (clauseOk B n.unpair.2.unpair.1) 1 0) :=
    (natRecursiveIn_clauseOk B).comp_primrec
      (Primrec.nat_iff.mp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  have hmul : Nat.Primrec fun s : ℕ ↦ s.unpair.1 * s.unpair.2 :=
    Primrec.nat_iff.mp <|
      Primrec.nat_mul.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)
  let b : ℕ × ℕ → Bool := fun q ↦
    (_root_.Nat.Partrec.Code.evaln q.2.unpair.2 (ofNat _root_.Nat.Partrec.Code e)
      (Nat.pair q.1 q.2.unpair.1)).isSome &&
    clauseOk B q.2.unpair.1
  have hb : ComputableIn {B.oracle} b := by
    refine ((hdom.recursiveIn.pair hall).map_primrec hmul).of_eq fun n ↦ ?_
    simp only [Seq.seq, decode_prod_val, decode_nat, Option.bind_some, Option.map_some,
      Part.coe_some, Part.map_eq_map, Part.map_some, Part.bind_some, Nat.unpair_pair, b]
    congr 1
    cases clauseOk B n.unpair.2.unpair.1 <;>
      cases (_root_.Nat.Partrec.Code.evaln n.unpair.2.unpair.2 (ofNat _root_.Nat.Partrec.Code e)
        (Nat.pair n.unpair.1 n.unpair.2.unpair.1)).isSome <;> rfl
  refine isSigma_one_iff.mpr ⟨b, hb, fun x ↦ ?_⟩
  rw [mem_enumOp]
  refine ⟨fun ⟨u, huW, hsub⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rw [mem_ceSet, ← _root_.Nat.Partrec.Code.exists_mem_domStage_iff] at huW
    obtain ⟨s, hs⟩ := huW; refine ⟨Nat.pair u s, ?_⟩
    simp only [b, Nat.unpair_pair, Bool.and_eq_true, clauseOk_eq_true_iff]
    exact ⟨_root_.Nat.Partrec.Code.mem_domStage.mp hs, hsub⟩
  · simp only [b, Bool.and_eq_true, clauseOk_eq_true_iff] at hk
    refine ⟨k.unpair.1, ?_, hk.2⟩
    rw [mem_ceSet, ← _root_.Nat.Partrec.Code.exists_mem_domStage_iff]
    exact ⟨k.unpair.2, _root_.Nat.Partrec.Code.mem_domStage.mpr hk.1⟩

/-- **Friedberg--Rogers relative $\Sigma^0_1$ theorem.** A subset `A ⊆ ℕ` is $\Sigma^0_1$ relative
to `B` if and only if `A` is enumeration reducible to `Set.totalGraph B`. -/
theorem isSigma_one_iff_enumerationReducible_totalGraph {A B : Set ℕ} :
    IsSigma B 1 (· ∈ A) ↔ EnumerationReducible A (Set.totalGraph B) :=
  ⟨sigma_one_imp_enumerationReducible_totalGraph, enumerationReducible_totalGraph_imp_sigma_one⟩

end FriedbergRogers

/-- Domain-form Friedberg--Rogers equivalence: `A` is the domain of a partial function recursive in
`{B.oracle}` if and only if `EnumerationReducible A (Set.totalGraph B)`. -/
theorem exists_recursiveIn_domain_iff_enumerationReducible_totalGraph {A B : Set ℕ} :
    (∃ f : ℕ →. ℕ, RecursiveIn {B.oracle} f ∧ ∀ x, x ∈ A ↔ (f x).Dom) ↔
      EnumerationReducible A (Set.totalGraph B) := by
  rw [← isSigma_one_iff_exists_recursiveIn_domain, isSigma_one_iff_enumerationReducible_totalGraph]

private lemma natRecursiveIn_cond_of_computableIn {O : Set (ℕ →. ℕ)} {b : ℕ × ℕ → Bool}
    (hb : ComputableIn O b) :
    Nat.RecursiveIn O fun n : ℕ ↦ Part.some (cond (b (n.unpair.1, n.unpair.2)) 1 0) := by
  have h1 : Nat.RecursiveIn O fun n ↦
      Part.bind (decode (α := ℕ × ℕ) n) fun p ↦ Part.some (encode (b p)) := hb
  refine h1.of_eq fun n ↦ ?_
  simp only [decode_prod_val, decode_nat, Option.bind_some, Option.map_some, Part.coe_some,
    Part.bind_some]
  cases b (n.unpair.1, n.unpair.2) <;> rfl

/-- Relativized Post's theorem at level one: `A.oracle` is Turing reducible to `B.oracle` if and
only if `(· ∈ A)` is $\Delta^0_1$ relative to `B`. -/
theorem turingReducible_oracle_iff_isDelta_one {A B : Set ℕ} :
    TuringReducible A.oracle B.oracle ↔ IsDelta B 1 (· ∈ A) := by
  constructor
  · intro hAB
    have hind := (A.turingReducible_iff_computableIn_indicator B.oracle).mp hAB
    have h0 : IsSigma B 0 (· ∈ A) :=
      isSigma_zero_iff.mpr ⟨fun x ↦ A.indicator 1 x == 1,
        Primrec.beq.computableIn.comp (hind.pair (ComputableIn.const 1)),
        fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    exact isDelta_iff.mpr ⟨h0.one_of_zero, (isPi_zero_iff.mpr h0).succ⟩
  · intro hA
    obtain ⟨hS, hP⟩ := isDelta_iff.mp hA
    obtain ⟨b₁, hb₁, heq₁⟩ := isSigma_one_iff.mp hS
    obtain ⟨b₀, hb₀, heq₀⟩ := isSigma_one_iff.mp (isSigma_not_iff.mpr hP)
    have hex : ∀ x : ℕ, ∃ y : ℕ, (b₁ (x, y) || b₀ (x, y)) = true := fun x ↦ by
      by_cases hx : x ∈ A
      · obtain ⟨y, hy⟩ := (heq₁ x).mp hx; exact ⟨y, by simp [hy]⟩
      · obtain ⟨y, hy⟩ := (heq₀ x).mp hx; exact ⟨y, by simp [hy]⟩
    have hor : ComputableIn {B.oracle} fun p : ℕ × ℕ ↦ !(b₁ p || b₀ p) :=
      Primrec.not.computableIn.comp (Primrec.or.computableIn.comp (hb₁.pair hb₀))
    have hfind : Nat.RecursiveIn {B.oracle} fun x : ℕ ↦
        Nat.rfind fun y ↦ Part.some (b₁ (x, y) || b₀ (x, y)) :=
      (natRecursiveIn_cond_of_computableIn hor).rfind.of_eq fun x ↦ by
        congr 1; funext y; simp only [Nat.unpair_pair]; cases b₁ (x, y) || b₀ (x, y) <;> rfl
    have htot := (natRecursiveIn_cond_of_computableIn hb₁).comp
      (Nat.RecursiveIn.pair (Nat.Primrec.id.recursiveIn (O := {B.oracle})) hfind)
    refine RecursiveIn.iff_nat.mpr (htot.of_eq fun x ↦ ?_)
    have hdom : (Nat.rfind fun y ↦ Part.some (b₁ (x, y) || b₀ (x, y))).Dom := by
      obtain ⟨y, hy⟩ := hex x; exact Nat.rfind_dom.mpr ⟨y, by simp [hy], fun _ ↦ trivial⟩
    obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp hdom
    have hspec := (Part.mem_some_iff.mp (Nat.rfind_spec hy₀)).symm
    have hval := Part.eq_some_iff.mpr hy₀
    simp only [Seq.seq, hval, id_eq, Part.coe_some, Part.map_eq_map, Part.map_some,
      Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair, Set.oracle_apply]
    by_cases hx : x ∈ A
    · have hf0 : b₀ (x, y₀) = false := Bool.eq_false_iff.mpr fun ht ↦ ((heq₀ x).mpr ⟨y₀, ht⟩) hx
      simp [hx, show b₁ (x, y₀) = true by simpa [hf0] using hspec]
    · have hf1 : b₁ (x, y₀) = false := Bool.eq_false_iff.mpr fun ht ↦ hx ((heq₁ x).mpr ⟨y₀, ht⟩)
      simp [hx, hf1]

/-- **Friedberg--Rogers Turing reducibility characterization.** `A.oracle` is Turing reducible to
`B.oracle` if and only if `Set.totalGraph A` is enumeration reducible to `Set.totalGraph B`. -/
theorem turingReducible_oracle_iff_enumerationReducible_totalGraph {A B : Set ℕ} :
    TuringReducible A.oracle B.oracle ↔
      EnumerationReducible (Set.totalGraph A) (Set.totalGraph B) := by
  rw [turingReducible_oracle_iff_isDelta_one, isDelta_iff, ← isSigma_not_iff, Set.totalGraph_def,
    turingJoin_enumerationReducible_iff, ← isSigma_one_iff_enumerationReducible_totalGraph,
    ← isSigma_one_iff_enumerationReducible_totalGraph]
  rfl

private def swapModFour (n : ℕ) : ℕ :=
  4 * (n / 4) + if n % 4 = 1 then 2 else if n % 4 = 2 then 1 else n % 4

private lemma primrec_swapModFour : Primrec swapModFour := by
  have hq : Primrec fun n : ℕ ↦ 4 * (n / 4) :=
    Primrec.nat_mul.comp (Primrec.const 4) (Primrec.nat_div.comp Primrec.id (Primrec.const 4))
  have hr : Primrec fun n : ℕ ↦ n % 4 := Primrec.nat_mod.comp Primrec.id (Primrec.const 4)
  exact Primrec.nat_add.comp hq
    (Primrec.ite (Primrec.eq.comp hr (Primrec.const 1)) (Primrec.const 2)
      (Primrec.ite (Primrec.eq.comp hr (Primrec.const 2)) (Primrec.const 1) hr))

private lemma swapModFour_eval (q : ℕ) :
    swapModFour (4 * q) = 4 * q ∧ swapModFour (4 * q + 1) = 4 * q + 2 ∧
      swapModFour (4 * q + 2) = 4 * q + 1 ∧ swapModFour (4 * q + 3) = 4 * q + 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only [swapModFour]
  · rw [show 4 * q / 4 = q by omega, show 4 * q % 4 = 0 by omega]; rfl
  · rw [show (4 * q + 1) / 4 = q by omega, show (4 * q + 1) % 4 = 1 by omega]; rfl
  · rw [show (4 * q + 2) / 4 = q by omega, show (4 * q + 2) % 4 = 2 by omega]; rfl
  · rw [show (4 * q + 3) / 4 = q by omega, show (4 * q + 3) % 4 = 3 by omega]; rfl

private lemma swapModFour_involutive : Function.Involutive swapModFour := fun n ↦ by
  have ⟨e0, e1, e2, e3⟩ := swapModFour_eval (n / 4)
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
  · rw [show n = 4 * (n / 4) by omega, e0, e0]
  · rw [show n = 4 * (n / 4) + 1 by omega, e1, e2]
  · rw [show n = 4 * (n / 4) + 2 by omega, e2, e1]
  · rw [show n = 4 * (n / 4) + 3 by omega, e3, e3]

/-- The total characteristic graph of a parity join `Set.totalGraph (A.turingJoin B)` is one-one
equivalent to `(Set.totalGraph A).turingJoin (Set.totalGraph B)` via the primitive recursive
involution swapping residue classes `1` and `2` modulo `4`. -/
theorem oneOneEquiv_totalGraph_turingJoin (A B : Set ℕ) :
    OneOneEquiv (· ∈ Set.totalGraph (A.turingJoin B))
      (· ∈ (Set.totalGraph A).turingJoin (Set.totalGraph B)) := by
  have hmem : ∀ n : ℕ, n ∈ Set.totalGraph (A.turingJoin B) ↔
      swapModFour n ∈ (Set.totalGraph A).turingJoin (Set.totalGraph B) := fun n ↦ by
    let q := n / 4
    have ⟨e0, e1, e2, e3⟩ := swapModFour_eval q
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h0 | h1 | h2 | h3
    · rw [show n = 4 * q by omega, e0, show 4 * q = 2 * (2 * q) by omega]; simp
    · rw [show n = 4 * q + 1 by omega, e1, show 4 * q + 1 = 2 * (2 * q) + 1 by omega,
        show 4 * q + 2 = 2 * (2 * q + 1) by omega]; simp
    · rw [show n = 4 * q + 2 by omega, e2, show 4 * q + 2 = 2 * (2 * q + 1) by omega,
        show 4 * q + 1 = 2 * (2 * q) + 1 by omega]; simp
    · rw [show n = 4 * q + 3 by omega, e3, show 4 * q + 3 = 2 * (2 * q + 1) + 1 by omega]; simp
  exact ⟨⟨swapModFour, primrec_swapModFour.to_comp, swapModFour_involutive.injective, hmem⟩,
    ⟨swapModFour, primrec_swapModFour.to_comp, swapModFour_involutive.injective,
      fun n ↦ by simpa [swapModFour_involutive n] using (hmem (swapModFour n)).symm⟩⟩

/-- `Set.totalGraph (A.turingJoin B)` and `(Set.totalGraph A).turingJoin (Set.totalGraph B)` are
enumeration equivalent. -/
theorem enumerationEquiv_totalGraph_turingJoin (A B : Set ℕ) :
    EnumerationEquiv (Set.totalGraph (A.turingJoin B))
      ((Set.totalGraph A).turingJoin (Set.totalGraph B)) :=
  ⟨OneOneReducible.enumerationReducible (oneOneEquiv_totalGraph_turingJoin A B).1,
    OneOneReducible.enumerationReducible (oneOneEquiv_totalGraph_turingJoin A B).2⟩

/-- Membership in `Set.totalGraph (∅ : Set ℕ) = {2 * x + 1 | x ∈ ℕ}` is computable. -/
theorem computablePred_mem_totalGraph_empty :
    ComputablePred (· ∈ Set.totalGraph (∅ : Set ℕ)) :=
  (Primrec.eq.comp Primrec.nat_bodd (Primrec.const true)).computablePred.of_eq fun n ↦ by
    simp [Set.mem_totalGraph]

/-- `Set.totalGraph (∅ : Set ℕ)` is enumeration equivalent to `∅`. -/
theorem enumerationEquiv_totalGraph_empty : EnumerationEquiv (Set.totalGraph (∅ : Set ℕ)) ∅ :=
  ⟨enumerationReducible_empty_iff.mpr computablePred_mem_totalGraph_empty.to_re,
    (rePred_iff_forall_enumerationReducible.mp REPred.empty) (Set.totalGraph (∅ : Set ℕ))⟩

/-- The subtype of set Turing degrees inside `TuringDegree`, consisting of degrees represented by
the characteristic oracle `A.oracle` of a subset `A ⊆ ℕ`. -/
abbrev SetTuringDegree : Type :=
  {d : TuringDegree // ∃ A : Set ℕ, d = toAntisymmetrization TuringReducible A.oracle}

/-- Set Turing degrees inherit binary suprema from `TuringDegree` via parity join. -/
noncomputable instance instSemilatticeSupSetTuringDegree : SemilatticeSup SetTuringDegree where
  sup x y := ⟨x.val ⊔ y.val, by
    obtain ⟨A, hA⟩ := x.property; obtain ⟨B, hB⟩ := y.property
    exact ⟨A.turingJoin B, by rw [hA, hB, TuringDegree.toAntisymmetrization_oracle_turingJoin]⟩⟩
  le_sup_left x y := le_sup_left (a := x.val) (b := y.val)
  le_sup_right x y := le_sup_right (a := x.val) (b := y.val)
  sup_le x y z := sup_le (a := x.val) (b := y.val) (c := z.val)

/-- The computable Turing degree `[(∅ : Set ℕ).oracle]_T` is the least element of
`SetTuringDegree`. -/
noncomputable instance instOrderBotSetTuringDegree : OrderBot SetTuringDegree where
  bot := ⟨toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle, ∅, rfl⟩
  bot_le x := by
    obtain ⟨A, hA⟩ := x.property
    change toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle ≤ x.val
    rw [hA, TauCeti.turingDegree_le_iff]; exact Set.empty_turingReducible A.oracle

private lemma setTuringDegree_le_iff_choose {x y : SetTuringDegree} :
    x ≤ y ↔ EnumerationReducible (Set.totalGraph x.property.choose)
        (Set.totalGraph y.property.choose) := by
  let A : Set ℕ := x.property.choose; let B : Set ℕ := y.property.choose
  have hx : x.val = toAntisymmetrization TuringReducible A.oracle := x.property.choose_spec
  have hy : y.val = toAntisymmetrization TuringReducible B.oracle := y.property.choose_spec
  change x.val ≤ y.val ↔ EnumerationReducible (Set.totalGraph A) (Set.totalGraph B)
  rw [hx, hy, TauCeti.turingDegree_le_iff,
    turingReducible_oracle_iff_enumerationReducible_totalGraph]

/-- **Friedberg--Rogers Turing order embedding.** Sending a set Turing degree `[A.oracle]_T` to the
enumeration degree `[Set.totalGraph A]_e` embeds `SetTuringDegree` order-isomorphically onto its
image inside `EnumerationDegree`. -/
noncomputable def totalGraphOrderEmbedding : SetTuringDegree ↪o EnumerationDegree where
  toFun x := toAntisymmetrization EnumerationReducible (Set.totalGraph x.property.choose)
  inj' _ _ hxy := le_antisymm
    (setTuringDegree_le_iff_choose.mpr (enumerationDegree_eq_iff.mp hxy).1)
    (setTuringDegree_le_iff_choose.mpr (enumerationDegree_eq_iff.mp hxy).2)
  map_rel_iff' := enumerationDegree_le_iff.trans setTuringDegree_le_iff_choose.symm

/-- Evaluating `totalGraphOrderEmbedding` on the degree of `A.oracle` gives
`[Set.totalGraph A]_e`. -/
@[simp, grind =]
theorem totalGraphOrderEmbedding_apply (A : Set ℕ) :
    totalGraphOrderEmbedding ⟨toAntisymmetrization TuringReducible A.oracle, A, rfl⟩ =
      toAntisymmetrization EnumerationReducible (Set.totalGraph A) := by
  let x : SetTuringDegree := ⟨toAntisymmetrization TuringReducible A.oracle, A, rfl⟩
  obtain ⟨h1, h2⟩ := (toAntisymmetrization_eq TuringReducible _ _).mp x.property.choose_spec.symm
  exact enumerationDegree_eq_iff.mpr
    ⟨turingReducible_oracle_iff_enumerationReducible_totalGraph.mp h1,
      turingReducible_oracle_iff_enumerationReducible_totalGraph.mp h2⟩

/-- `totalGraphOrderEmbedding` preserves the least element `⊥`. -/
@[simp, grind =]
theorem totalGraphOrderEmbedding_map_bot : totalGraphOrderEmbedding ⊥ = ⊥ := by
  change totalGraphOrderEmbedding
      ⟨toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle, ∅, rfl⟩ = ⊥
  rw [totalGraphOrderEmbedding_apply, bot_enumerationDegree_eq, enumerationDegree_eq_iff]
  exact enumerationEquiv_totalGraph_empty

/-- `totalGraphOrderEmbedding` preserves binary suprema `⊔`. -/
@[simp, grind =]
theorem totalGraphOrderEmbedding_map_sup (x y : SetTuringDegree) :
    totalGraphOrderEmbedding (x ⊔ y) = totalGraphOrderEmbedding x ⊔ totalGraphOrderEmbedding y := by
  obtain ⟨d₁, A, rfl⟩ := x; obtain ⟨d₂, B, rfl⟩ := y
  have hsup : (⟨toAntisymmetrization TuringReducible A.oracle, A, rfl⟩ : SetTuringDegree) ⊔
      ⟨toAntisymmetrization TuringReducible B.oracle, B, rfl⟩ =
      ⟨toAntisymmetrization TuringReducible (A.turingJoin B).oracle, A.turingJoin B, rfl⟩ := by
    apply Subtype.ext; exact (TuringDegree.toAntisymmetrization_oracle_turingJoin A B).symm
  rw [hsup, totalGraphOrderEmbedding_apply, totalGraphOrderEmbedding_apply,
    totalGraphOrderEmbedding_apply, toAntisymmetrization_enumerationReducible_sup,
    enumerationDegree_eq_iff]
  exact enumerationEquiv_totalGraph_turingJoin A B

end Enumeration

end PaperLib
