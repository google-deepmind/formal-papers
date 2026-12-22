module

public import PaperLib.GroupTheory.FinitelyPresentedSemigroup.Basic

/-!
# Finite-Index Band Congruences and Unions of Semigroups

Theory of band congruences on semigroups, congruence-class fiber subsemigroups, and the
Araújo--Branco--Fernandes--Gomes--Ruškuc theorems showing that a semigroup decomposed by a
finite-index band congruence is finitely generated (respectively, finitely presented) whenever
every congruence-class subsemigroup is finitely generated (respectively, finitely presented).

## Main declarations

- `Con.IsBandCongruence`, `Con.isBand_quotient_iff_isBandCongruence`,
  `Con.isBand_quotient_iff_forall_rel_mul_self`, `Con.isBand_quotient_iff_forall_class_mul_mem`,
  `Con.classSubsemigroup`, `Con.classSubsemigroup_nonempty`,
  `Con.pairwise_disjoint_classSubsemigroup`, `Con.iUnion_classSubsemigroup`,
  `Con.mul_mem_classSubsemigroup`: characterizations of congruences with band quotients and their
  congruence-class subsemigroups.
- `Semigroup.IsBand.mul_mul_self_left`, `Semigroup.IsBand.mul_self_right`,
  `Semigroup.isMulFG_of_finite_band_quotient`,
  `Semigroup.isFinitelyPresented_of_finite_band_quotient`: band absorption identities and finite
  generation and finite presentability of finite-index band unions.
- `Semigroup.isMulFG_of_finiteIndex_con_subsemigroup`,
  `Semigroup.isFinitelyPresented_of_finiteIndex_con_subsemigroup`,
  `Semigroup.IsBand.fiberSubsemigroup`, `Semigroup.IsBand.ker_quotient`,
  `Semigroup.isMulFG_of_mulHom_finite_band`, `Semigroup.isFinitelyPresented_of_mulHom_finite_band`,
  `Semigroup.isMulFG_of_finite_partition_subsemigroup`,
  `Semigroup.isFinitelyPresented_of_finite_partition_subsemigroup`,
  `Semigroup.isMulFG_prod_of_finite_band`, `Semigroup.isFinitelyPresented_prod_of_finite_band`:
  congruence-class, band-homomorphism fiber, finite-partition, and direct-product interfaces.
- `Semigroup.nontrivial_infinite_noncomm_isFinitelyPresented_bandUnion_witness`,
  `Semigroup.not_isMulFG_leftZeroSemigroup_nat`,
  `Semigroup.exists_band_congruence_fp_classes_not_isFinitelyPresented`: concrete infinite
  non-commutative witness and finite-index hypothesis sharpness counterexample.

## References

* Jung Won Cho, Nik Ruskuc, *On Finite Presentability of Subsemigroups of the Monogenic Free
  Inverse Semigroup*, arXiv:2404.05244 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v

/-! ### 1. Band Congruences and Congruence-Class Subsemigroups -/

namespace Con
section BandCongruence
variable {S : Type u} [Semigroup S]

/-- A congruence `ρ` on a semigroup `S` is a *band congruence* if `ρ (s * s) s` for all `s : S`. -/
def IsBandCongruence (ρ : Con S) : Prop := ∀ s : S, ρ (s * s) s

lemma isBandCongruence_def (ρ : Con S) : ρ.IsBandCongruence = ∀ s : S, ρ (s * s) s := rfl

@[simp, grind =] theorem isBandCongruence_iff {ρ : Con S} :
    ρ.IsBandCongruence ↔ ∀ s : S, ρ (s * s) s := Iff.rfl

/-- `ρ.Quotient` is a band if and only if `ρ (s * s) s` holds for every `s : S`. -/
theorem isBand_quotient_iff_forall_rel_mul_self {ρ : Con S} :
    Semigroup.IsBand ρ.Quotient ↔ ∀ s : S, ρ (s * s) s := by
  rw [Semigroup.isBand_iff]
  exact ⟨fun h s ↦ ρ.eq.mp (by simpa only [Con.coe_mul] using h (s : ρ.Quotient)),
    fun h q ↦ Con.induction_on q fun s ↦ by rw [← Con.coe_mul, ρ.eq]; exact h s⟩

/-- `ρ.Quotient` is a band if and only if `ρ` is a band congruence (`Con.IsBandCongruence`). -/
theorem isBand_quotient_iff_isBandCongruence {ρ : Con S} :
    Semigroup.IsBand ρ.Quotient ↔ ρ.IsBandCongruence :=
  isBand_quotient_iff_forall_rel_mul_self

/-- `ρ.Quotient` is a band if and only if every `ρ`-congruence class `{x : S | ρ.mkMulHom x = i}`
is closed under multiplication in `S`. -/
theorem isBand_quotient_iff_forall_class_mul_mem {ρ : Con S} :
    Semigroup.IsBand ρ.Quotient ↔
      ∀ i : ρ.Quotient, ∀ ⦃x y : S⦄,
        ρ.mkMulHom x = i → ρ.mkMulHom y = i → ρ.mkMulHom (x * y) = i := by
  refine ⟨fun hB i x y hx hy ↦ by rw [map_mul, hx, hy, Semigroup.isBand_iff.mp hB i], fun h ↦ ?_⟩
  rw [Semigroup.isBand_iff]
  intro i
  refine Con.induction_on i fun s ↦ ?_
  simpa only [map_mul, Con.mkMulHom_apply] using h (ρ.mkMulHom s) rfl rfl

/-- Bundled congruence-class subsemigroup `{x : S | ρ.mkMulHom x = i}` associated to
`i : ρ.Quotient` when `ρ.Quotient` is a band. -/
def classSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient) (i : ρ.Quotient) :
    Subsemigroup S where
  carrier := {x : S | ρ.mkMulHom x = i}
  mul_mem' hx hy := isBand_quotient_iff_forall_class_mul_mem.mp hB i hx hy

lemma classSubsemigroup_def {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient) (i : ρ.Quotient) :
    (ρ.classSubsemigroup hB i).carrier = {x : S | ρ.mkMulHom x = i} := rfl

@[simp, grind =] theorem mem_classSubsemigroup_iff {ρ : Con S} {hB : Semigroup.IsBand ρ.Quotient}
    {i : ρ.Quotient} {x : S} :
    x ∈ ρ.classSubsemigroup hB i ↔ (x : ρ.Quotient) = i := Iff.rfl

/-- Membership in `Con.classSubsemigroup` expressed via `Con.mkMulHom`. -/
theorem mem_classSubsemigroup_iff_mkMulHom {ρ : Con S} {hB : Semigroup.IsBand ρ.Quotient}
    {i : ρ.Quotient} {x : S} :
    x ∈ ρ.classSubsemigroup hB i ↔ ρ.mkMulHom x = i := Iff.rfl

@[simp, grind =] theorem coe_classSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient)
    (i : ρ.Quotient) :
    (ρ.classSubsemigroup hB i : Set S) = {x : S | (x : ρ.Quotient) = i} := rfl

/-- Every element `s : S` belongs to the congruence-class subsemigroup of its own quotient class. -/
theorem self_mem_classSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient) (s : S) :
    s ∈ ρ.classSubsemigroup hB (ρ.mkMulHom s) := rfl

/-- Every congruence-class subsemigroup `ρ.classSubsemigroup hB i` is nonempty as a set in `S`. -/
theorem classSubsemigroup_nonempty {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient)
    (i : ρ.Quotient) :
    (ρ.classSubsemigroup hB i : Set S).Nonempty :=
  Con.induction_on i fun s ↦ ⟨s, rfl⟩

/-- `Nonempty` instance on the subtype of each congruence-class subsemigroup. -/
instance instNonemptyClassSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient)
    (i : ρ.Quotient) :
    Nonempty (ρ.classSubsemigroup hB i) :=
  (ρ.classSubsemigroup_nonempty hB i).to_subtype

/-- Distinct quotient classes have disjoint congruence-class subsemigroups. -/
theorem disjoint_classSubsemigroup_of_ne {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient)
    {i j : ρ.Quotient} (hij : i ≠ j) :
    Disjoint (ρ.classSubsemigroup hB i : Set S) (ρ.classSubsemigroup hB j : Set S) :=
  Set.disjoint_left.mpr fun _ hxi hxj ↦ hij (hxi.symm.trans hxj)

/-- The congruence-class subsemigroups `{ρ.classSubsemigroup hB i}` are pairwise disjoint. -/
theorem pairwise_disjoint_classSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient) :
    Pairwise fun i j ↦
      Disjoint (ρ.classSubsemigroup hB i : Set S) (ρ.classSubsemigroup hB j : Set S) :=
  fun _ _ hij ↦ ρ.disjoint_classSubsemigroup_of_ne hB hij

/-- The union of all congruence-class subsemigroups `ρ.classSubsemigroup hB i` equals `Set.univ`. -/
theorem iUnion_classSubsemigroup {ρ : Con S} (hB : Semigroup.IsBand ρ.Quotient) :
    (⋃ i : ρ.Quotient, (ρ.classSubsemigroup hB i : Set S)) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun s ↦ Set.mem_iUnion.mpr ⟨(s : ρ.Quotient), rfl⟩

/-- Grading law `S_i * S_j ⊆ S_{i * j}` for congruence-class subsemigroups. -/
theorem mul_mem_classSubsemigroup {ρ : Con S} {hB : Semigroup.IsBand ρ.Quotient}
    {i j : ρ.Quotient} {x y : S}
    (hx : x ∈ ρ.classSubsemigroup hB i) (hy : y ∈ ρ.classSubsemigroup hB j) :
    x * y ∈ ρ.classSubsemigroup hB (i * j) := by
  rw [mem_classSubsemigroup_iff, Con.coe_mul,
    mem_classSubsemigroup_iff.mp hx, mem_classSubsemigroup_iff.mp hy]

end BandCongruence
end Con

/-! ### 2. Finite Generation and Finite Presentability of Finite-Index Band Unions -/

namespace Semigroup
section BandAbsorption
variable {B : Type u} [Semigroup B]

/-- Left absorption identity `i * (i * j) = i * j` in any band `B`. -/
theorem IsBand.mul_mul_self_left (hB : IsBand B) (i j : B) : i * (i * j) = i * j := by
  rw [← mul_assoc, isBand_iff.mp hB i]

/-- Right absorption identity `(i * j) * j = i * j` in any band `B`. -/
theorem IsBand.mul_self_right (hB : IsBand B) (i j : B) : i * j * j = i * j := by
  rw [mul_assoc, isBand_iff.mp hB j]

end BandAbsorption

section BandUnionMain
variable {S : Type u} [Semigroup S]

/-- If `ρ` is a finite-index congruence on `S` whose quotient is a band and every congruence-class
subsemigroup `ρ.classSubsemigroup hB i` is finitely generated, then `S` is finitely generated. -/
theorem isMulFG_of_finite_band_quotient (ρ : Con S) [Finite ρ.Quotient]
    (hB : IsBand ρ.Quotient) (hfg : ∀ i : ρ.Quotient, (ρ.classSubsemigroup hB i).FG) :
    IsMulFG S := by
  choose X hX_eq hX_fin using fun i : ρ.Quotient ↦ Subsemigroup.fg_iff.mp (hfg i)
  refine isMulFG_iff_finite.mpr ⟨⋃ i : ρ.Quotient, X i, Set.finite_iUnion hX_fin,
    eq_top_iff.mpr fun s _ ↦ ?_⟩
  have hs : s ∈ Subsemigroup.closure (X (ρ.mkMulHom s)) := by
    rw [hX_eq]; exact ρ.self_mem_classSubsemigroup hB s
  exact Subsemigroup.closure_mono (Set.subset_iUnion X (ρ.mkMulHom s)) hs

private lemma sigmaMap_cast {I : Type*} {A : I → Type*} {i j : I} (h : i = j)
    (w : FreeSemigroup (A i)) :
    FreeSemigroup.map (Sigma.mk j) (h ▸ w) = FreeSemigroup.map (Sigma.mk i) w := by
  subst h; rfl

/-- **Araújo--Branco--Fernandes--Gomes--Ruškuc Theorem**: if `ρ` is a finite-index congruence on a
semigroup `S` whose quotient `ρ.Quotient` is a band and every congruence-class subsemigroup
`ρ.classSubsemigroup hB i` is finitely presented, then `S` is finitely presented. -/
theorem isFinitelyPresented_of_finite_band_quotient (ρ : Con S) [Finite ρ.Quotient]
    (hB : IsBand ρ.Quotient)
    (hfp : ∀ i : ρ.Quotient, IsFinitelyPresented (ρ.classSubsemigroup hB i)) :
    IsFinitelyPresented S := by
  choose A hfinA R_i θ_i hR_fin hDef using fun i : ρ.Quotient ↦
    isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, 0}.mp (hfp i)
  have := hfinA
  let Atot := Σ i : ρ.Quotient, A i
  let ι : ∀ i : ρ.Quotient, FreeSemigroup (A i) →ₙ* FreeSemigroup Atot :=
    fun i ↦ FreeSemigroup.map (Sigma.mk i)
  let θ : Atot → S := fun x ↦ (θ_i x.1 x.2).val
  have hlift_ι : ∀ (i : ρ.Quotient) (w : FreeSemigroup (A i)),
      FreeSemigroup.lift θ (ι i w) = (FreeSemigroup.lift (θ_i i) w).val := fun i w ↦
    DFunLike.congr_fun
      (FreeSemigroup.hom_ext rfl :
        (FreeSemigroup.lift θ).comp (ι i) =
          (MulMemClass.subtype (ρ.classSubsemigroup hB i)).comp (FreeSemigroup.lift (θ_i i))) w
  have hsurj : Function.Surjective (FreeSemigroup.lift θ) := fun s ↦ by
    let i : ρ.Quotient := ρ.mkMulHom s
    obtain ⟨w, hw⟩ := (hDef i).surjective_lift ⟨s, ρ.self_mem_classSubsemigroup hB s⟩
    exact ⟨ι i w, (hlift_ι i w).trans (congrArg Subtype.val hw)⟩
  have hcross_ex : ∀ (i j : ρ.Quotient) (a : A i) (b : A j),
      ∃ w : FreeSemigroup (A (i * j)),
        (FreeSemigroup.lift (θ_i (i * j)) w).val = (θ_i i a).val * (θ_i j b).val := fun i j a b ↦ by
    have hmem : (θ_i i a).val * (θ_i j b).val ∈ ρ.classSubsemigroup hB (i * j) :=
      Con.mul_mem_classSubsemigroup (θ_i i a).property (θ_i j b).property
    obtain ⟨w, hw⟩ := (hDef (i * j)).surjective_lift ⟨(θ_i i a).val * (θ_i j b).val, hmem⟩
    exact ⟨w, congrArg Subtype.val hw⟩
  choose wCross hwCross using hcross_ex
  let crossPair : {p : Atot × Atot // p.1.1 ≠ p.2.1} → FreeSemigroup Atot × FreeSemigroup Atot :=
    fun ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, _⟩ ↦
      (FreeSemigroup.of ⟨i, a⟩ * FreeSemigroup.of ⟨j, b⟩, ι (i * j) (wCross i j a b))
  let R_tot : Set (FreeSemigroup Atot × FreeSemigroup Atot) :=
    (⋃ i : ρ.Quotient, SemigroupPresentation.mapRels (Sigma.mk i) (R_i i)) ∪ Set.range crossPair
  have hR_tot_fin : R_tot.Finite :=
    (Set.finite_iUnion fun i ↦ SemigroupPresentation.finite_mapRels _ (hR_fin i)).union
      (Set.finite_range crossPair)
  have hsound : ∀ u v, (u, v) ∈ R_tot →
      FreeSemigroup.lift θ u = FreeSemigroup.lift θ v := by
    rintro u v (hmem | ⟨⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, _⟩, hEq⟩)
    · rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
      rcases SemigroupPresentation.mem_mapRels_iff.mp hi with ⟨⟨r, s⟩, hrs, rfl, rfl⟩
      change FreeSemigroup.lift θ (ι i r) = FreeSemigroup.lift θ (ι i s)
      rw [hlift_ι, hlift_ι, (hDef i).lift_eq_of_mem hrs]
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [map_mul, FreeSemigroup.lift_of, FreeSemigroup.lift_of, hlift_ι, hwCross]
  let c := SemigroupPresentation.con R_tot
  have hcross_con : ∀ {i j : ρ.Quotient} (hne : i ≠ j) (a : A i) (b : A j),
      c (FreeSemigroup.of ⟨i, a⟩ * FreeSemigroup.of ⟨j, b⟩) (ι (i * j) (wCross i j a b)) :=
    fun hne a b ↦ SemigroupPresentation.con_of_mem (Or.inr ⟨⟨(⟨_, a⟩, ⟨_, b⟩), hne⟩, rfl⟩)
  have hleft_of : ∀ {i k : ρ.Quotient} (hik : i * k = k) (a : A i) (w : FreeSemigroup (A k)),
      ∃ w₁ : FreeSemigroup (A k), c (FreeSemigroup.of ⟨i, a⟩ * ι k w) (ι k w₁) := by
    intro i k hik a w
    by_cases heq : i = k
    · subst heq
      exact ⟨FreeSemigroup.of a * w, by rw [map_mul (ι i), FreeSemigroup.map_of]; exact c.refl _⟩
    · induction w using FreeSemigroup.recOnMul with
      | ih1 c₀ =>
        refine ⟨hik ▸ wCross i k a c₀, ?_⟩
        rw [show ι k (FreeSemigroup.of c₀) = FreeSemigroup.of ⟨k, c₀⟩ from rfl,
          show ι k (hik ▸ wCross i k a c₀) = ι (i * k) (wCross i k a c₀) from sigmaMap_cast hik _]
        exact hcross_con heq a c₀
      | ih2 c₀ w' _ _ =>
        let w₀ : FreeSemigroup (A k) := hik ▸ wCross i k a c₀
        have hw₀ : ι k w₀ = ι (i * k) (wCross i k a c₀) := sigmaMap_cast hik _
        refine ⟨w₀ * w', ?_⟩
        rw [map_mul (ι k), show ι k (FreeSemigroup.of c₀) = FreeSemigroup.of ⟨k, c₀⟩ from rfl,
          ← mul_assoc, map_mul (ι k), hw₀]
        exact c.mul (hcross_con heq a c₀) (c.refl (ι k w'))
  have hright_of : ∀ {k j : ρ.Quotient} (hkj : k * j = k) (w : FreeSemigroup (A k)) (b : A j),
      ∃ w₁ : FreeSemigroup (A k), c (ι k w * FreeSemigroup.of ⟨j, b⟩) (ι k w₁) := by
    intro k j hkj w b
    by_cases heq : k = j
    · subst heq
      exact ⟨w * FreeSemigroup.of b, by rw [map_mul (ι k), FreeSemigroup.map_of]; exact c.refl _⟩
    · induction w using FreeSemigroup.recOnMul with
      | ih1 c₀ =>
        refine ⟨hkj ▸ wCross k j c₀ b, ?_⟩
        rw [show ι k (FreeSemigroup.of c₀) = FreeSemigroup.of ⟨k, c₀⟩ from rfl,
          show ι k (hkj ▸ wCross k j c₀ b) = ι (k * j) (wCross k j c₀ b) from sigmaMap_cast hkj _]
        exact hcross_con heq c₀ b
      | ih2 c₀ w' _ ihw' =>
        obtain ⟨w₁, hw₁⟩ := ihw'
        refine ⟨FreeSemigroup.of c₀ * w₁, ?_⟩
        rw [map_mul (ι k), mul_assoc, map_mul (ι k)]
        exact c.mul (c.refl _) hw₁
  have hright_word : ∀ {k j : ρ.Quotient} (hkj : k * j = k) (v : FreeSemigroup (A j))
      (w : FreeSemigroup (A k)),
      ∃ w₂ : FreeSemigroup (A k), c (ι k w * ι j v) (ι k w₂) := by
    intro k j hkj v
    induction v using FreeSemigroup.recOnMul with
    | ih1 b =>
      intro w
      rw [show ι j (FreeSemigroup.of b) = FreeSemigroup.of ⟨j, b⟩ from rfl]
      exact hright_of hkj w b
    | ih2 b v' _ ihv' =>
      intro w
      obtain ⟨w₁, hw₁⟩ := hright_of hkj w b
      obtain ⟨w₂, hw₂⟩ := ihv' w₁
      refine ⟨w₂, ?_⟩
      rw [map_mul (ι j), show ι j (FreeSemigroup.of b) = FreeSemigroup.of ⟨j, b⟩ from rfl,
        ← mul_assoc]
      exact c.trans (c.mul hw₁ (c.refl (ι j v'))) hw₂
  have hmul_homog : ∀ (i j : ρ.Quotient) (u : FreeSemigroup (A i)) (v : FreeSemigroup (A j)),
      ∃ z : FreeSemigroup (A (i * j)), c (ι i u * ι j v) (ι (i * j) z) := by
    intro i j u v
    by_cases hij : i = j
    · subst hij
      have hii : i = i * i := (isBand_iff.mp hB i).symm
      refine ⟨hii ▸ (u * v), ?_⟩
      rw [show ι (i * i) (hii ▸ (u * v)) = ι i (u * v) from sigmaMap_cast hii _, map_mul (ι i)]
      exact c.refl _
    · induction u using FreeSemigroup.recOnMul with
      | ih1 a =>
        rw [show ι i (FreeSemigroup.of a) = FreeSemigroup.of ⟨i, a⟩ from rfl]
        induction v using FreeSemigroup.recOnMul with
        | ih1 b =>
          rw [show ι j (FreeSemigroup.of b) = FreeSemigroup.of ⟨j, b⟩ from rfl]
          exact ⟨wCross i j a b, hcross_con hij a b⟩
        | ih2 b v' _ _ =>
          obtain ⟨z, hz⟩ := hright_word (hB.mul_self_right i j) v' (wCross i j a b)
          refine ⟨z, ?_⟩
          rw [map_mul (ι j), show ι j (FreeSemigroup.of b) = FreeSemigroup.of ⟨j, b⟩ from rfl,
            ← mul_assoc]
          exact c.trans (c.mul (hcross_con hij a b) (c.refl (ι j v'))) hz
      | ih2 a u' _ ihu' =>
        obtain ⟨z₀, hz₀⟩ := ihu'
        obtain ⟨z, hz⟩ := hleft_of (hB.mul_mul_self_left i j) a z₀
        refine ⟨z, ?_⟩
        rw [map_mul (ι i), show ι i (FreeSemigroup.of a) = FreeSemigroup.of ⟨i, a⟩ from rfl,
          mul_assoc]
        exact c.trans (c.mul (c.refl _) hz₀) hz
  have hred : ∀ W : FreeSemigroup Atot,
      ∃ (k : ρ.Quotient) (w : FreeSemigroup (A k)), c W (ι k w) := fun W ↦ by
    induction W using FreeSemigroup.recOnMul with
    | ih1 x => exact ⟨x.1, FreeSemigroup.of x.2, c.refl _⟩
    | ih2 x W' _ ihW' =>
      obtain ⟨j, v, hW'⟩ := ihW'
      obtain ⟨z, hz⟩ := hmul_homog x.1 j (FreeSemigroup.of x.2) v
      exact ⟨x.1 * j, z, c.trans (c.mul (c.refl _) hW') hz⟩
  have hker_le : c ≤ Con.ker (FreeSemigroup.lift θ) :=
    Con.conGen_le.mpr fun u v huv ↦ hsound u v huv
  refine (isDefinedByPresentation_iff_surjective_and_forall.mpr
    ⟨hsurj, hsound, fun W₁ W₂ hEq ↦ ?_⟩ :
      IsDefinedByPresentation S R_tot θ).isFinitelyPresented hR_tot_fin
  obtain ⟨k₁, w₁, hw₁⟩ := hred W₁
  obtain ⟨k₂, w₂, hw₂⟩ := hred W₂
  have heval_eq : FreeSemigroup.lift θ (ι k₁ w₁) = FreeSemigroup.lift θ (ι k₂ w₂) :=
    (hker_le hw₁).symm.trans (hEq.trans (hker_le hw₂))
  have hk_eq : k₁ = k₂ := by
    have hk₁ : (FreeSemigroup.lift θ (ι k₁ w₁) : ρ.Quotient) = k₁ := by
      rw [hlift_ι]; exact (FreeSemigroup.lift (θ_i k₁) w₁).property
    have hk₂ : (FreeSemigroup.lift θ (ι k₂ w₂) : ρ.Quotient) = k₂ := by
      rw [hlift_ι]; exact (FreeSemigroup.lift (θ_i k₂) w₂).property
    exact hk₁.symm.trans ((congrArg (fun s : S ↦ (s : ρ.Quotient)) heval_eq).trans hk₂)
  subst hk_eq
  have hw_sub : FreeSemigroup.lift (θ_i k₁) w₁ = FreeSemigroup.lift (θ_i k₁) w₂ :=
    Subtype.ext ((hlift_ι k₁ w₁).symm.trans (heval_eq.trans (hlift_ι k₁ w₂)))
  have hpush : SemigroupPresentation.con (R_i k₁) ≤ Con.comap (ι k₁) (map_mul (ι k₁)) c :=
    Con.conGen_le.mpr fun r s hrs ↦ SemigroupPresentation.con_of_mem
      (Or.inl (Set.mem_iUnion.mpr ⟨k₁, SemigroupPresentation.mem_mapRels_iff.mpr
        ⟨(r, s), hrs, rfl, rfl⟩⟩))
  exact c.trans hw₁ (c.trans (hpush ((hDef k₁).lift_eq_iff.mp hw_sub)) (c.symm hw₂))

end BandUnionMain

/-! ### 3. Congruence-Class, Band-Homomorphism Fiber, Partition, and Product Interfaces -/

section ErgonomicInterfaces

/-- Finite generation criterion for a semigroup admitting a finite-index congruence `ρ` whose
equivalence classes are finitely generated subsemigroups. -/
theorem isMulFG_of_finiteIndex_con_subsemigroup {S : Type u} [Semigroup S]
    (ρ : Con S) [Finite ρ.Quotient]
    (hsub : ∀ c : ρ.Quotient, ∀ ⦃x y : S⦄,
      ρ.mkMulHom x = c → ρ.mkMulHom y = c → ρ.mkMulHom (x * y) = c)
    (hfg : ∀ c : ρ.Quotient,
      (⟨{x : S | ρ.mkMulHom x = c}, fun hx hy ↦ hsub c hx hy⟩ : Subsemigroup S).FG) :
    IsMulFG S :=
  isMulFG_of_finite_band_quotient ρ (Con.isBand_quotient_iff_forall_class_mul_mem.mpr hsub) hfg

/-- Finite presentability criterion for a semigroup admitting a finite-index congruence `ρ` whose
equivalence classes are finitely presented subsemigroups. -/
theorem isFinitelyPresented_of_finiteIndex_con_subsemigroup {S : Type u} [Semigroup S]
    (ρ : Con S) [Finite ρ.Quotient]
    (hsub : ∀ c : ρ.Quotient, ∀ ⦃x y : S⦄,
      ρ.mkMulHom x = c → ρ.mkMulHom y = c → ρ.mkMulHom (x * y) = c)
    (hfp : ∀ c : ρ.Quotient, IsFinitelyPresented
      (⟨{x : S | ρ.mkMulHom x = c}, fun hx hy ↦ hsub c hx hy⟩ : Subsemigroup S)) :
    IsFinitelyPresented S :=
  isFinitelyPresented_of_finite_band_quotient ρ
    (Con.isBand_quotient_iff_forall_class_mul_mem.mpr hsub) hfp

/-- The fiber `{x : S | π x = b}` of a semigroup homomorphism `π : S →ₙ* B` into a band `B` as a
`Subsemigroup S`. -/
def IsBand.fiberSubsemigroup {S : Type u} {B : Type v} [Semigroup S] [Semigroup B]
    (hB : IsBand B) (π : S →ₙ* B) (b : B) : Subsemigroup S where
  carrier := {x : S | π x = b}
  mul_mem' hx hy := by
    change π (_ * _) = b
    rw [map_mul, hx, hy, isBand_iff.mp hB b]

lemma IsBand.fiberSubsemigroup_def {S : Type u} {B : Type v} [Semigroup S] [Semigroup B]
    (hB : IsBand B) (π : S →ₙ* B) (b : B) :
    (hB.fiberSubsemigroup π b).carrier = {x : S | π x = b} := rfl

@[simp, grind =] theorem IsBand.mem_fiberSubsemigroup_iff {S : Type u} {B : Type v}
    [Semigroup S] [Semigroup B] {hB : IsBand B} {π : S →ₙ* B} {b : B} {x : S} :
    x ∈ hB.fiberSubsemigroup π b ↔ π x = b := Iff.rfl

@[simp, grind =] theorem IsBand.coe_fiberSubsemigroup {S : Type u} {B : Type v}
    [Semigroup S] [Semigroup B] (hB : IsBand B) (π : S →ₙ* B) (b : B) :
    (hB.fiberSubsemigroup π b : Set S) = {x : S | π x = b} := rfl

private lemma ker_quotient_finite_of_mulHom {S : Type u} {B : Type v} [Semigroup S] [Semigroup B]
    [Finite B] (π : S →ₙ* B) : Finite (Con.ker π).Quotient :=
  Finite.of_injective (fun q ↦ Con.liftOn q π fun _ _ h ↦ h) fun q₁ q₂ ↦
    Con.induction_on₂ q₁ q₂ fun _ _ hq ↦ (Con.ker π).eq.mpr hq

/-- For any homomorphism `π : S →ₙ* B` into a band `B`, the kernel quotient `(Con.ker π).Quotient`
is a band. -/
theorem IsBand.ker_quotient {S : Type u} {B : Type v} [Semigroup S] [Semigroup B]
    (hB : IsBand B) (π : S →ₙ* B) : IsBand (Con.ker π).Quotient :=
  Con.isBand_quotient_iff_forall_rel_mul_self.mpr fun s ↦ by
    change π (s * s) = π s; rw [map_mul, isBand_iff.mp hB (π s)]

private lemma classSubsemigroup_ker_eq_fiberSubsemigroup {S : Type u} {B : Type v}
    [Semigroup S] [Semigroup B] (hB : IsBand B) (π : S →ₙ* B) (s : S) :
    (Con.ker π).classSubsemigroup (hB.ker_quotient π)
      ((Con.ker π).mkMulHom s) = hB.fiberSubsemigroup π (π s) := by
  ext x
  simp only [Con.mem_classSubsemigroup_iff, Con.mkMulHom_apply, Con.eq, Con.ker_rel,
    IsBand.mem_fiberSubsemigroup_iff]

/-- If `π : S →ₙ* B` is a semigroup homomorphism into a finite band `B` whose fibers are finitely
generated subsemigroups, then `S` is finitely generated. -/
theorem isMulFG_of_mulHom_finite_band {S : Type u} {B : Type v} [Semigroup S] [Semigroup B]
    [Finite B] (hB : IsBand B) (π : S →ₙ* B)
    (hfg : ∀ b : B, (hB.fiberSubsemigroup π b).FG) : IsMulFG S := by
  have : Finite (Con.ker π).Quotient := ker_quotient_finite_of_mulHom π
  refine isMulFG_of_finite_band_quotient (Con.ker π) (hB.ker_quotient π)
    fun q ↦ Con.induction_on q fun s ↦ ?_
  change ((Con.ker π).classSubsemigroup _ ((Con.ker π).mkMulHom s)).FG
  rw [classSubsemigroup_ker_eq_fiberSubsemigroup hB π s]
  exact hfg (π s)

/-- If `π : S →ₙ* B` is a semigroup homomorphism into a finite band `B` whose fibers are finitely
presented subsemigroups, then `S` is finitely presented. -/
theorem isFinitelyPresented_of_mulHom_finite_band {S : Type u} {B : Type v}
    [Semigroup S] [Semigroup B] [Finite B] (hB : IsBand B) (π : S →ₙ* B)
    (hfp : ∀ b : B, IsFinitelyPresented (hB.fiberSubsemigroup π b)) : IsFinitelyPresented S := by
  have : Finite (Con.ker π).Quotient := ker_quotient_finite_of_mulHom π
  refine isFinitelyPresented_of_finite_band_quotient (Con.ker π)
    (hB.ker_quotient π) fun q ↦ Con.induction_on q fun s ↦ ?_
  change IsFinitelyPresented ((Con.ker π).classSubsemigroup _ ((Con.ker π).mkMulHom s))
  rw [classSubsemigroup_ker_eq_fiberSubsemigroup hB π s]
  exact hfp (π s)

private def partitionCon {S : Type u} {I : Type v} [Semigroup S] (T : I → Subsemigroup S)
    (hcov : ∀ s : S, ∃ i : I, s ∈ T i)
    (hdisj : Pairwise fun i j ↦ Disjoint (T i : Set S) (T j : Set S))
    (hmul : ∀ i j : I, ∃ k : I, ∀ ⦃x : S⦄, x ∈ T i → ∀ ⦃y : S⦄, y ∈ T j → x * y ∈ T k) :
    Con S where
  r x y := ∃ i : I, x ∈ T i ∧ y ∈ T i
  iseqv :=
    ⟨fun x ↦ let ⟨i, hx⟩ := hcov x; ⟨i, hx, hx⟩,
     fun ⟨i, hx, hy⟩ ↦ ⟨i, hy, hx⟩,
     fun ⟨i, hx, hyi⟩ ⟨j, hyj, hz⟩ ↦ by
       have hij : i = j := by
         by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hyi hyj
       subst hij; exact ⟨i, hx, hz⟩⟩
  mul' := fun ⟨i, hx₁, hx₂⟩ ⟨j, hy₁, hy₂⟩ ↦
    let ⟨k, hk⟩ := hmul i j; ⟨k, hk hx₁ hy₁, hk hx₂ hy₂⟩

private lemma partitionCon_finite_and_class_eq {S : Type u} {I : Type v} [Semigroup S] [Finite I]
    (T : I → Subsemigroup S) (hcov : ∀ s : S, ∃ i : I, s ∈ T i)
    (hdisj : Pairwise fun i j ↦ Disjoint (T i : Set S) (T j : Set S))
    (hmul : ∀ i j : I, ∃ k : I, ∀ ⦃x : S⦄, x ∈ T i → ∀ ⦃y : S⦄, y ∈ T j → x * y ∈ T k) :
    let ρ := partitionCon T hcov hdisj hmul
    Finite ρ.Quotient ∧ ∃ hB : IsBand ρ.Quotient,
      ∀ q : ρ.Quotient, ∃ i : I, ρ.classSubsemigroup hB q = T i := by
  intro ρ
  choose idx hidx using fun s ↦ hcov s
  have huniq : ∀ {s : S} {i : I}, s ∈ T i → idx s = i := fun {s i} hsi ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hidx s) hsi
  have hfin : Finite ρ.Quotient :=
    Finite.of_injective
      (fun q ↦ Con.liftOn q idx fun x y ⟨i, hx, hy⟩ ↦ (huniq hx).trans (huniq hy).symm)
      fun q₁ q₂ ↦ Con.induction_on₂ q₁ q₂ fun x y hxy ↦
        have hxy' : idx x = idx y := hxy
        ρ.eq.mpr ⟨idx x, hidx x, hxy' ▸ hidx y⟩
  have hB : IsBand ρ.Quotient :=
    Con.isBand_quotient_iff_forall_rel_mul_self.mpr fun s ↦
      ⟨idx s, (T (idx s)).mul_mem (hidx s) (hidx s), hidx s⟩
  refine ⟨hfin, hB, fun q ↦ Con.induction_on q fun s ↦ ⟨idx s, ?_⟩⟩
  ext x
  simp only [Con.mem_classSubsemigroup_iff, Con.eq]
  exact ⟨fun ⟨i, hxi, hsi⟩ ↦ huniq hsi ▸ hxi, fun hx ↦ ⟨idx s, hx, hidx s⟩⟩

/-- If a semigroup `S` is partitioned into a finite family of pairwise disjoint finitely generated
subsemigroups `T : I → Subsemigroup S` such that every product `T i * T j` lies inside some `T k`,
then `S` is finitely generated. -/
theorem isMulFG_of_finite_partition_subsemigroup {S : Type u} {I : Type v} [Semigroup S] [Finite I]
    (T : I → Subsemigroup S) (hcov : ∀ s : S, ∃ i : I, s ∈ T i)
    (hdisj : Pairwise fun i j ↦ Disjoint (T i : Set S) (T j : Set S))
    (hmul : ∀ i j : I, ∃ k : I, ∀ ⦃x : S⦄, x ∈ T i → ∀ ⦃y : S⦄, y ∈ T j → x * y ∈ T k)
    (hfg : ∀ i : I, (T i).FG) : IsMulFG S := by
  obtain ⟨hfin, hB, hcl⟩ := partitionCon_finite_and_class_eq T hcov hdisj hmul
  exact @isMulFG_of_finite_band_quotient S _ _ hfin hB fun q ↦
    let ⟨i, hi⟩ := hcl q; hi ▸ hfg i

/-- If a semigroup `S` is partitioned into a finite family of pairwise disjoint finitely presented
subsemigroups `T : I → Subsemigroup S` such that every product `T i * T j` lies inside some `T k`,
then `S` is finitely presented. -/
theorem isFinitelyPresented_of_finite_partition_subsemigroup {S : Type u} {I : Type v}
    [Semigroup S] [Finite I] (T : I → Subsemigroup S) (hcov : ∀ s : S, ∃ i : I, s ∈ T i)
    (hdisj : Pairwise fun i j ↦ Disjoint (T i : Set S) (T j : Set S))
    (hmul : ∀ i j : I, ∃ k : I, ∀ ⦃x : S⦄, x ∈ T i → ∀ ⦃y : S⦄, y ∈ T j → x * y ∈ T k)
    (hfp : ∀ i : I, IsFinitelyPresented (T i)) : IsFinitelyPresented S := by
  obtain ⟨hfin, hB, hcl⟩ := partitionCon_finite_and_class_eq T hcov hdisj hmul
  exact @isFinitelyPresented_of_finite_band_quotient S _ _ hfin hB fun q ↦
    let ⟨i, hi⟩ := hcl q; hi ▸ hfp i

private def bandFiberProdMulEquiv {B : Type u} {T : Type v} [Semigroup B] [Semigroup T]
    (hB : IsBand B) (b : B) :
    T ≃* hB.fiberSubsemigroup (⟨Prod.fst, fun _ _ ↦ rfl⟩ : B × T →ₙ* B) b where
  toFun t := ⟨(b, t), rfl⟩
  invFun x := x.val.2
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (isBand_iff.mp hB b).symm rfl)

/-- The direct product `B × T` of a finite band `B` with a finitely generated semigroup `T` is
finitely generated. -/
theorem isMulFG_prod_of_finite_band {B : Type u} {T : Type v} [Semigroup B] [Semigroup T]
    [Finite B] (hB : IsBand B) [IsMulFG T] : IsMulFG (B × T) := by
  let π : B × T →ₙ* B := ⟨Prod.fst, fun _ _ ↦ rfl⟩
  refine isMulFG_of_mulHom_finite_band hB π fun b ↦ ?_
  change IsMulFG (hB.fiberSubsemigroup π b)
  exact (isMulFG_congr (bandFiberProdMulEquiv (T := T) hB b)).mp ‹_›

/-- The direct product `B × T` of a finite band `B` with a finitely presented semigroup `T` is
finitely presented. -/
theorem isFinitelyPresented_prod_of_finite_band {B : Type u} {T : Type v}
    [Semigroup B] [Semigroup T] [Finite B] (hB : IsBand B) (hT : IsFinitelyPresented T) :
    IsFinitelyPresented (B × T) :=
  isFinitelyPresented_of_mulHom_finite_band hB (⟨Prod.fst, fun _ _ ↦ rfl⟩ : B × T →ₙ* B) fun b ↦
    hT.of_mulEquiv (bandFiberProdMulEquiv hB b)

end ErgonomicInterfaces

/-! ### 4. Concrete Infinite Non-Commutative Witness and Sharpness Counterexample -/

section Witnesses

private def freeSemigroupUnitMulEquivPNat : FreeSemigroup Unit ≃* Multiplicative ℕ+ :=
  let φ : FreeSemigroup Unit →ₙ* Multiplicative ℕ+ :=
    FreeSemigroup.lift fun _ ↦ Multiplicative.ofAdd 1
  let ψ : Multiplicative ℕ+ → FreeSemigroup Unit :=
    fun x ↦ ppow (FreeSemigroup.of ()) (Multiplicative.toAdd x)
  { toFun := φ
    invFun := ψ
    left_inv := fun w ↦ by
      induction w using FreeSemigroup.recOnMul with
      | ih1 u => cases u; rfl
      | ih2 u y _ ihy =>
        cases u
        change ppow (FreeSemigroup.of ()) (Multiplicative.toAdd (φ (FreeSemigroup.of () * y))) =
          FreeSemigroup.of () * y
        rw [map_mul, show φ (FreeSemigroup.of ()) = Multiplicative.ofAdd 1 from rfl,
          toAdd_mul, toAdd_ofAdd, ppow_add, ppow_one]
        exact congrArg (FreeSemigroup.of () * ·) ihy
    right_inv := fun x ↦ by
      have hpow : ∀ n : ℕ+, φ (ppow (FreeSemigroup.of ()) n) = Multiplicative.ofAdd n :=
        fun n ↦ PNat.recOn n rfl fun k ih ↦ by
          rw [ppow_succ, map_mul, ih,
            show φ (FreeSemigroup.of ()) = Multiplicative.ofAdd 1 from rfl, ← ofAdd_add]
      exact (hpow (Multiplicative.toAdd x)).trans (ofAdd_toAdd x)
    map_mul' := map_mul φ }

/-- Concrete `[Nontrivial]`, infinite, non-commutative semigroup witness
`LeftZeroSemigroup Bool × Multiplicative ℕ+` proved finitely presented as a two-class band union
via `isFinitelyPresented_of_finite_band_quotient`. -/
theorem nontrivial_infinite_noncomm_isFinitelyPresented_bandUnion_witness :
    let S := LeftZeroSemigroup Bool × Multiplicative ℕ+
    let π : S →ₙ* LeftZeroSemigroup Bool := ⟨Prod.fst, fun _ _ ↦ rfl⟩
    let ρ : Con S := Con.ker π
    Nontrivial S ∧ Infinite S ∧ (∃ x y : S, x * y ≠ y * x) ∧
      Finite ρ.Quotient ∧ IsBand ρ.Quotient ∧
      (∀ i : ρ.Quotient, IsFinitelyPresented (ρ.classSubsemigroup
        ((LeftZeroSemigroup.isLeftZeroSemigroup Bool).isRectangularBand.isBand.ker_quotient π) i)) ∧
      IsFinitelyPresented S := by
  intro S π ρ
  have hB₀ : IsBand (LeftZeroSemigroup Bool) :=
    (LeftZeroSemigroup.isLeftZeroSemigroup Bool).isRectangularBand.isBand
  have hfin : Finite ρ.Quotient := ker_quotient_finite_of_mulHom π
  have hBρ : IsBand ρ.Quotient := hB₀.ker_quotient π
  have hfp_pnat : IsFinitelyPresented (Multiplicative ℕ+) :=
    (isFinitelyPresented_freeSemigroup Unit).of_mulEquiv freeSemigroupUnitMulEquivPNat
  have hclasses : ∀ i : ρ.Quotient, IsFinitelyPresented (ρ.classSubsemigroup hBρ i) := fun q ↦
    Con.induction_on q fun s ↦ by
      change IsFinitelyPresented ((Con.ker π).classSubsemigroup hBρ ((Con.ker π).mkMulHom s))
      rw [classSubsemigroup_ker_eq_fiberSubsemigroup hB₀ π s]
      exact hfp_pnat.of_mulEquiv (bandFiberProdMulEquiv hB₀ (π s))
  have hinf : Infinite S :=
    Infinite.of_injective (fun n : ℕ+ ↦ ((⟨true⟩, Multiplicative.ofAdd n) : S))
      fun _ _ h ↦ Multiplicative.ofAdd.injective (congrArg Prod.snd h)
  have hnontriv : Nontrivial S := inferInstance
  refine ⟨hnontriv, hinf,
    ⟨(⟨true⟩, Multiplicative.ofAdd 1), (⟨false⟩, Multiplicative.ofAdd 1), fun h ↦ by
      have hb : true = false := congrArg (fun p : S ↦ p.1.val) h; cases hb⟩,
    hfin, hBρ, hclasses,
    @isFinitelyPresented_of_finite_band_quotient S _ ρ hfin hBρ hclasses⟩

/-- `LeftZeroSemigroup ℕ` is not finitely generated, since every subset is already closed under
left-zero multiplication. -/
theorem not_isMulFG_leftZeroSemigroup_nat : ¬ IsMulFG (LeftZeroSemigroup ℕ) := by
  intro hfg
  obtain ⟨F, hF_fin, hF_eq⟩ := isMulFG_iff_finite.mp hfg
  let U : Subsemigroup (LeftZeroSemigroup ℕ) := ⟨F, fun hx _ ↦ hx⟩
  have huniv : (Set.univ : Set (LeftZeroSemigroup ℕ)) ⊆ F := fun x _ ↦
    (Subsemigroup.closure_le (S := U)).mpr Set.Subset.rfl (hF_eq.symm ▸ Subsemigroup.mem_top x)
  have hfin : Finite (LeftZeroSemigroup ℕ) := Set.finite_univ_iff.mp (hF_fin.subset huniv)
  have hinf : Infinite (LeftZeroSemigroup ℕ) :=
    Infinite.of_injective (LeftZeroSemigroup.equiv ℕ).symm
      (LeftZeroSemigroup.equiv ℕ).symm.injective
  exact @not_finite (LeftZeroSemigroup ℕ) hinf hfin

/-- Sharpness of the `[Finite ρ.Quotient]` hypothesis in `isMulFG_of_finite_band_quotient` and
`isFinitelyPresented_of_finite_band_quotient`: on `LeftZeroSemigroup ℕ`, the equality congruence
`⊥` has band quotient and finite singleton congruence classes (each finitely presented), yet
`LeftZeroSemigroup ℕ` is neither finitely generated nor finitely presented. -/
theorem exists_band_congruence_fp_classes_not_isFinitelyPresented :
    ∃ (S : Type) (_ : Semigroup S) (ρ : Con S) (hB : IsBand ρ.Quotient),
      (∀ i : ρ.Quotient, IsFinitelyPresented (ρ.classSubsemigroup hB i)) ∧
      ¬ IsMulFG S ∧ ¬ IsFinitelyPresented S := by
  let S := LeftZeroSemigroup ℕ
  let ρ : Con S := ⊥
  have hB : IsBand ρ.Quotient :=
    Con.isBand_quotient_iff_forall_rel_mul_self.mpr fun _ ↦ rfl
  refine ⟨S, inferInstance, ρ, hB, fun q ↦ Con.induction_on q fun s ↦ ?_,
    not_isMulFG_leftZeroSemigroup_nat,
    fun hfp ↦ not_isMulFG_leftZeroSemigroup_nat hfp.isMulFG⟩
  have : Subsingleton (ρ.classSubsemigroup hB (s : ρ.Quotient)) :=
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
      have hxs : x = s := ρ.eq.mp hx
      have hys : y = s := ρ.eq.mp hy
      exact hxs.trans hys.symm⟩
  exact isFinitelyPresented_of_finite
    (S := ρ.classSubsemigroup hB (s : ρ.Quotient))

end Witnesses
end Semigroup
