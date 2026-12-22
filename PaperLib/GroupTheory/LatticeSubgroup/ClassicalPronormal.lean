module

public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.Group

/-!
# Classical Subgroup Conjugation and Pronormal Subgroups

This module develops classical subgroup conjugation `Subgroup.conj` and pronormality
(`Subgroup.IsPronormal` and relative pronormality `Subgroup.IsPronormalIn`) on arbitrary groups:

1. **Subgroup conjugation (`Subgroup.conj`)**: `Subgroup.conj x H` is the image of `H` under
   `MulAut.conj x`, i.e. the subgroup $x H x^{-1}$, together with membership, group-action,
   lattice, normalizer, homomorphism, and `subgroupOf` APIs.
2. **Pronormal subgroups (`Subgroup.IsPronormal`, `Subgroup.IsPronormalIn`)**: `H` is pronormal
   in `G` if for every `x : G` there exists `y ∈ H ⊔ Subgroup.conj x H` with
   `Subgroup.conj y H = Subgroup.conj x H`; `H.IsPronormalIn K` holds iff `H ≤ K` and
   `(H.subgroupOf K).IsPronormal`.
3. **Permanence and structural theorems (in Lean with standard axioms)**:
   - Normal subgroups, subgroups of index `2`, and maximal subgroups (`IsCoatom`) are pronormal.
   - Pronormality passes to intermediate overgroups (`Subgroup.IsPronormal.of_le`,
     `Subgroup.IsPronormalIn.mono`), conjugates (`Subgroup.IsPronormal.conj'`), surjective images
     (`Subgroup.IsPronormal.map`), and any overgroup of `normalizer H` (making `normalizer H`
     both abnormal and self-normalizing).
   - **Subnormality theorem**: every pronormal subnormal subgroup is normal
     (`Subgroup.IsPronormal.normal_of_isSubnormal` and
     `Subgroup.IsPronormalIn.normal_of_isSubnormal`).
   - **Nilpotent rigidity**: in a nilpotent group (or nilpotent intermediate subgroup), pronormality
     coincides with normality (`Subgroup.IsPronormal.normal_iff_of_isNilpotent`).
4. **Non-abelian witnesses**:
   - `alternatingGroup α` is pronormal in `Equiv.Perm α`.
   - In `Equiv.Perm (Fin 4)` ($S_4$), the $8$-element Sylow $2$-subgroup
     `closure {Equiv.swap 1 3, c[0, 1, 2, 3]}` has index `3`, is pronormal, and is not normal.
   - In `Equiv.Perm (Fin 4)` ($S_4$), `zpowers (Equiv.swap 0 1 * Equiv.swap 2 3)` is not pronormal.
   - In `DihedralGroup 4`, `zpowers (DihedralGroup.sr 0)` is neither normal nor pronormal.

## Main declarations

- `Subgroup.conj`, `Subgroup.conj_def`, `Subgroup.mem_conj_iff`, `Subgroup.conj_one`,
  `Subgroup.conj_mul`, `Subgroup.conj_inv`, `Subgroup.conj_conj_inv`, `Subgroup.conj_mono`,
  `Subgroup.conj_eq_self_of_normal`, `Subgroup.conj_map_hom`, `Subgroup.conj_subgroupOf`,
  `Subgroup.normalizer_conj`.
- `Subgroup.IsPronormal`, `Subgroup.isPronormal_def`, `Subgroup.isPronormal_iff`,
  `Subgroup.IsPronormalIn`, `Subgroup.isPronormalIn_def`, `Subgroup.isPronormalIn_iff`,
  `Subgroup.isPronormalIn_top_iff`, `Subgroup.isPronormalIn_iff_subgroupOf`.
- `Subgroup.Normal.isPronormal`, `Subgroup.IsPronormalIn.of_normal_subgroupOf`,
  `Subgroup.IsPronormal.of_le`, `Subgroup.IsPronormalIn.mono`, `Subgroup.IsPronormal.conj'`,
  `Subgroup.IsPronormal.exists_mem_sup_conj_eq`, `Subgroup.IsPronormalIn.map`,
  `Subgroup.IsPronormal.map`, `Subgroup.IsPronormal.of_index_eq_two`,
  `Subgroup.IsPronormal.normalizer`, `Subgroup.IsPronormal.of_isCoatom`,
  `Subgroup.IsPronormal.normal_of_isSubnormal`, `Subgroup.IsPronormalIn.normal_of_isSubnormal`,
  `Subgroup.IsPronormal.normal_iff_of_isNilpotent`,
  `Subgroup.IsPronormalIn.normal_subgroupOf_iff_of_isNilpotent`.
- `Subgroup.isPronormal_alternatingGroup`, `Subgroup.permFinFour_dihedral_witness`,
  `Subgroup.not_isPronormal_zpowers_permFinFour`,
  `Subgroup.not_isPronormal_zpowers_sr_dihedralFour`.

## References

* Iffat Jahan, Ananya Manas, *Pronormal L-subgroups of an L-group*, arXiv:2506.21652 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Subgroup

/-! ### 1. Subgroup Conjugation (`Subgroup.conj`) -/

section Conj

variable {G : Type*} [Group G]

/-- The conjugate subgroup `x H x⁻¹ = { x * h * x⁻¹ | h ∈ H }` of `H : Subgroup G` by
`x : G`. -/
def conj (x : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj x).toMonoidHom

/-- Definitional unfolding of `Subgroup.conj`. -/
theorem conj_def (x : G) (H : Subgroup G) :
    conj x H = H.map (MulAut.conj x).toMonoidHom :=
  rfl

/-- Membership in the conjugate subgroup `Subgroup.conj x H`. -/
@[simp, grind =]
theorem mem_conj_iff {x g : G} {H : Subgroup G} :
    g ∈ conj x H ↔ x⁻¹ * g * x ∈ H := by
  rw [conj_def, mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro hg
    refine ⟨x⁻¹ * g * x, hg, ?_⟩
    simp [mul_assoc]

/-- Existential membership characterization for `Subgroup.conj x H`. -/
theorem mem_conj_iff_exists {x g : G} {H : Subgroup G} :
    g ∈ conj x H ↔ ∃ h ∈ H, x * h * x⁻¹ = g :=
  Iff.rfl

/-- If `h ∈ H`, then `x * h * x⁻¹ ∈ Subgroup.conj x H`. -/
theorem conj_mem_conj {x h : G} {H : Subgroup G} (hh : h ∈ H) :
    x * h * x⁻¹ ∈ conj x H :=
  mem_conj_iff.mpr (by simpa [mul_assoc] using hh)

/-- Conjugating by the identity fixes every subgroup. -/
@[simp]
theorem conj_one (H : Subgroup G) : conj 1 H = H := by
  ext g
  simp

/-- Iterated conjugation composes multiplicatively: `conj (x * y) H = conj x (conj y H)`. -/
theorem conj_mul (x y : G) (H : Subgroup G) :
    conj (x * y) H = conj x (conj y H) := by
  ext g
  simp [mul_assoc]

/-- Conjugating by `x⁻¹` undoes conjugation by `x`. -/
@[simp]
theorem conj_inv (x : G) (H : Subgroup G) : conj x⁻¹ (conj x H) = H := by
  rw [← conj_mul, inv_mul_cancel, conj_one]

/-- Conjugating by `x` undoes conjugation by `x⁻¹`. -/
@[simp]
theorem conj_conj_inv (x : G) (H : Subgroup G) : conj x (conj x⁻¹ H) = H := by
  rw [← conj_mul, mul_inv_cancel, conj_one]

/-- Galois-style equivalence `conj x H ≤ K ↔ H ≤ conj x⁻¹ K`. -/
theorem conj_le_iff_le_conj_inv {x : G} {H K : Subgroup G} :
    conj x H ≤ K ↔ H ≤ conj x⁻¹ K := by
  constructor
  · intro h g hg
    simpa [mul_assoc] using h (conj_mem_conj hg)
  · intro h g hg
    rw [mem_conj_iff] at hg
    have hx := h hg
    rw [mem_conj_iff, inv_inv] at hx
    simpa [mul_assoc] using hx

/-- Equational equivalence `conj x H = K ↔ H = conj x⁻¹ K`. -/
theorem conj_eq_iff_eq_conj_inv {x : G} {H K : Subgroup G} :
    conj x H = K ↔ H = conj x⁻¹ K := by
  constructor
  · rintro rfl
    exact (conj_inv x H).symm
  · rintro rfl
    exact conj_conj_inv x K

/-- Conjugation by a fixed element is monotone on subgroups. -/
@[gcongr]
theorem conj_mono {x : G} {H K : Subgroup G} (h : H ≤ K) :
    conj x H ≤ conj x K :=
  fun _ hg ↦ mem_conj_iff.mpr (h (mem_conj_iff.mp hg))

/-- Conjugation by `x` reflects subgroup inclusion. -/
@[simp]
theorem conj_le_conj_iff {x : G} {H K : Subgroup G} :
    conj x H ≤ conj x K ↔ H ≤ K :=
  ⟨fun h ↦ by simpa using conj_mono (x := x⁻¹) h, conj_mono⟩

/-- Conjugation by `x` is injective on subgroups. -/
@[simp]
theorem conj_inj {x : G} {H K : Subgroup G} :
    conj x H = conj x K ↔ H = K :=
  ⟨fun h ↦ by simpa using congrArg (conj x⁻¹) h, fun h ↦ h ▸ rfl⟩

/-- Conjugation distributes over binary joins of subgroups. -/
theorem conj_sup (x : G) (H K : Subgroup G) :
    conj x (H ⊔ K) = conj x H ⊔ conj x K :=
  map_sup H K (MulAut.conj x).toMonoidHom

/-- Conjugation distributes over binary meets of subgroups. -/
theorem conj_inf (x : G) (H K : Subgroup G) :
    conj x (H ⊓ K) = conj x H ⊓ conj x K :=
  map_inf H K (MulAut.conj x).toMonoidHom (MulAut.conj x).injective

/-- Characterization of normalizer membership via `Subgroup.conj`. -/
theorem mem_normalizer_iff_conj_eq {x : G} {H : Subgroup G} :
    x ∈ normalizer (H : Set G) ↔ conj x H = H :=
  mem_normalizer_iff_map_conj_eq

/-- A subgroup is normal iff every conjugate equals itself. -/
theorem normal_iff_forall_conj_eq {H : Subgroup G} :
    H.Normal ↔ ∀ x : G, conj x H = H :=
  normal_iff_map_conj_eq

/-- Conjugating a normal subgroup fixes it. -/
@[simp]
theorem conj_eq_self_of_normal (x : G) (H : Subgroup G) [H.Normal] :
    conj x H = H :=
  Normal.map_conj_eq H x

/-- Images under group homomorphisms intertwine subgroup conjugation. -/
theorem conj_map_hom {G' : Type*} [Group G'] (f : G →* G') (x : G) (H : Subgroup G) :
    (conj x H).map f = conj (f x) (H.map f) := by
  rw [conj_def, conj_def, map_map, map_map]
  refine congrArg (fun φ : G →* G' ↦ H.map φ) ?_
  ext h
  simp

/-- Restricting a conjugate subgroup along `H.subgroupOf K` agrees with conjugating inside
`K`. -/
theorem conj_subgroupOf (H K : Subgroup G) (k : ↥K) :
    conj k (H.subgroupOf K) = (conj (k : G) H).subgroupOf K := by
  ext ⟨g, hg⟩
  simp [mem_subgroupOf]

/-- If `H ≤ K` and `x ∈ K`, then `conj x H ≤ K`. -/
theorem conj_le_of_le {H K : Subgroup G} (hHK : H ≤ K) {x : G} (hx : x ∈ K) :
    conj x H ≤ K := by
  intro g hg
  rw [mem_conj_iff] at hg
  have hconj : x * (x⁻¹ * g * x) * x⁻¹ ∈ K :=
    K.mul_mem (K.mul_mem hx (hHK hg)) (K.inv_mem hx)
  have hge : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
  rwa [← hge]

/-- Conjugation commutes with taking the normalizer. -/
theorem normalizer_conj (x : G) (H : Subgroup G) :
    normalizer ((conj x H : Subgroup G) : Set G) = conj x (normalizer (H : Set G)) := by
  ext y
  rw [mem_normalizer_iff_conj_eq, mem_conj_iff, mem_normalizer_iff_conj_eq, ← conj_mul,
    ← conj_inj (x := x⁻¹), ← conj_mul, conj_inv, mul_assoc]

end Conj

/-! ### 2. Pronormal and Relatively Pronormal Subgroups -/

section PronormalDefs

variable {G : Type*} [Group G]

/-- A subgroup `H : Subgroup G` is *pronormal* in `G` if for every `x : G`, `H` and
`Subgroup.conj x H` are already conjugate by an element of `H ⊔ Subgroup.conj x H`. -/
def IsPronormal (H : Subgroup G) : Prop :=
  ∀ x : G, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H

/-- Definitional unfolding of `Subgroup.IsPronormal`. -/
theorem isPronormal_def (H : Subgroup G) :
    H.IsPronormal = (∀ x : G, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H) :=
  rfl

/-- Characterization of `Subgroup.IsPronormal`. -/
@[grind =]
theorem isPronormal_iff {H : Subgroup G} :
    H.IsPronormal ↔ ∀ x : G, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H :=
  Iff.rfl

/-- A subgroup `H` is *pronormal in* `K` if `H ≤ K` and for every `x ∈ K` there exists
`y ∈ H ⊔ Subgroup.conj x H` such that `Subgroup.conj y H = Subgroup.conj x H`. -/
def IsPronormalIn (H K : Subgroup G) : Prop :=
  H ≤ K ∧ ∀ x ∈ K, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H

/-- Definitional unfolding of `Subgroup.IsPronormalIn`. -/
theorem isPronormalIn_def (H K : Subgroup G) :
    H.IsPronormalIn K = (H ≤ K ∧ ∀ x ∈ K, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H) :=
  rfl

/-- Characterization of `Subgroup.IsPronormalIn`. -/
@[grind =]
theorem isPronormalIn_iff {H K : Subgroup G} :
    H.IsPronormalIn K ↔ H ≤ K ∧ ∀ x ∈ K, ∃ y ∈ H ⊔ conj x H, conj y H = conj x H :=
  Iff.rfl

/-- Pronormality in `⊤` coincides with `Subgroup.IsPronormal`. -/
@[simp]
theorem isPronormalIn_top_iff {H : Subgroup G} :
    H.IsPronormalIn ⊤ ↔ H.IsPronormal := by
  simp [isPronormalIn_iff, isPronormal_iff]

/-- Every subgroup is pronormal in itself. -/
theorem isPronormalIn_self (H : Subgroup G) : H.IsPronormalIn H := by
  refine ⟨le_rfl, fun x hx ↦ ⟨1, one_mem _, ?_⟩⟩
  rw [conj_one]
  exact (mem_normalizer_iff_conj_eq.mp (le_normalizer hx)).symm

private lemma subgroupOf_sup_of_le {A B K : Subgroup G} (hA : A ≤ K) (hB : B ≤ K) :
    (A ⊔ B).subgroupOf K = A.subgroupOf K ⊔ B.subgroupOf K := by
  apply map_injective K.subtype_injective
  rw [map_sup, subgroupOf_map_subtype, subgroupOf_map_subtype, subgroupOf_map_subtype,
    inf_of_le_left hA, inf_of_le_left hB, inf_of_le_left (sup_le hA hB)]

/-- Relative pronormality `H.IsPronormalIn K` is equivalent to pronormality of `H.subgroupOf K`
as a subgroup of `↥K`. -/
theorem isPronormalIn_iff_subgroupOf {H K : Subgroup G} (hHK : H ≤ K) :
    H.IsPronormalIn K ↔ (H.subgroupOf K).IsPronormal := by
  rw [isPronormalIn_iff, isPronormal_iff]
  refine ⟨fun ⟨_, h⟩ k ↦ ?_, fun h ↦ ⟨hHK, fun x hx ↦ ?_⟩⟩
  · obtain ⟨y, hySup, hyEq⟩ := h (k : G) k.property
    have hconjK : conj (k : G) H ≤ K := conj_le_of_le hHK k.property
    have hyK : y ∈ K := sup_le hHK hconjK hySup
    refine ⟨⟨y, hyK⟩, ?_, ?_⟩
    · rw [conj_subgroupOf, ← subgroupOf_sup_of_le hHK hconjK]
      exact hySup
    · rw [conj_subgroupOf, conj_subgroupOf, hyEq]
  · obtain ⟨⟨y, hyK⟩, hySup, hyEq⟩ := h ⟨x, hx⟩
    have hconjK : conj x H ≤ K := conj_le_of_le hHK hx
    have hconjyK : conj y H ≤ K := conj_le_of_le hHK hyK
    refine ⟨y, ?_, ?_⟩
    · rw [conj_subgroupOf, ← subgroupOf_sup_of_le hHK hconjK] at hySup
      exact hySup
    · have hmap := congrArg (map K.subtype) hyEq
      rwa [conj_subgroupOf, conj_subgroupOf, map_subgroupOf_eq_of_le hconjyK,
        map_subgroupOf_eq_of_le hconjK] at hmap

/-- Any conjugate of a pronormal subgroup is pronormal. -/
theorem IsPronormal.conj' {H : Subgroup G} (hH : H.IsPronormal) (g : G) :
    (conj g H).IsPronormal := by
  intro x
  obtain ⟨y, hySup, hyEq⟩ := hH (g⁻¹ * x * g)
  refine ⟨g * y * g⁻¹, ?_, ?_⟩
  · have hmem : g * y * g⁻¹ ∈ conj g (H ⊔ conj (g⁻¹ * x * g) H) :=
      conj_mem_conj hySup
    have hx_eq : g * (g⁻¹ * x * g) = x * g := by group
    rwa [conj_sup, ← conj_mul, hx_eq, conj_mul] at hmem
  · rw [← conj_mul, ← conj_mul]
    have hconj : conj (g * y * g⁻¹ * g) H = conj (g * y) H := by simp [mul_assoc]
    rw [hconj, conj_mul, hyEq, ← conj_mul]
    have hRHS : conj (g * (g⁻¹ * x * g)) H = conj (x * g) H := by simp [mul_assoc]
    rw [hRHS, conj_mul]

/-- A subgroup `H` is pronormal iff its conjugate `Subgroup.conj g H` is pronormal. -/
theorem isPronormal_conj_iff {H : Subgroup G} (g : G) :
    (conj g H).IsPronormal ↔ H.IsPronormal :=
  ⟨fun h ↦ by simpa using h.conj' g⁻¹, fun h ↦ h.conj' g⟩

/-- If `H` is pronormal, any two conjugates `conj x H` and `conj z H` are conjugate inside
`conj x H ⊔ conj z H`. -/
theorem IsPronormal.exists_mem_sup_conj_eq {H : Subgroup G} (hH : H.IsPronormal)
    (x z : G) : ∃ y ∈ conj x H ⊔ conj z H, conj y (conj x H) = conj z H := by
  obtain ⟨y, hySup, hyEq⟩ := (hH.conj' x) (z * x⁻¹)
  have hconj : conj (z * x⁻¹) (conj x H) = conj z H := by
    rw [← conj_mul]
    simp
  rw [hconj] at hySup hyEq
  exact ⟨y, hySup, hyEq⟩

end PronormalDefs

/-! ### 3. Classical Structural Properties -/

section ClassicalProperties

variable {G : Type*} [Group G]

/-- Every normal subgroup is pronormal. -/
theorem Normal.isPronormal {H : Subgroup G} (hH : H.Normal) : H.IsPronormal :=
  fun x ↦ ⟨1, one_mem _, by rw [conj_one, conj_eq_self_of_normal]⟩

/-- The trivial subgroup `⊥` is pronormal. -/
@[simp]
theorem isPronormal_bot : (⊥ : Subgroup G).IsPronormal :=
  normal_bot.isPronormal

/-- The whole subgroup `⊤` is pronormal. -/
@[simp]
theorem isPronormal_top : (⊤ : Subgroup G).IsPronormal :=
  normal_top.isPronormal

/-- If `H ≤ K` is normal in `K`, then `H` is pronormal in `K`. -/
theorem IsPronormalIn.of_normal_subgroupOf {H K : Subgroup G} (hHK : H ≤ K)
    (hN : (H.subgroupOf K).Normal) : H.IsPronormalIn K :=
  (isPronormalIn_iff_subgroupOf hHK).mpr hN.isPronormal

/-- Pronormality descends to intermediate subgroups `H ≤ K`. -/
theorem IsPronormal.of_le {H K : Subgroup G} (hHK : H ≤ K) (hH : H.IsPronormal) :
    H.IsPronormalIn K :=
  ⟨hHK, fun x _ ↦ hH x⟩

/-- Relative pronormality restricts to intermediate subgroups `H ≤ K ≤ L`. -/
theorem IsPronormalIn.mono {H K L : Subgroup G} (hHK : H ≤ K) (hKL : K ≤ L)
    (hL : H.IsPronormalIn L) : H.IsPronormalIn K :=
  ⟨hHK, fun x hx ↦ hL.2 x (hKL hx)⟩

/-- Relative pronormality pushes forward along any group homomorphism. -/
theorem IsPronormalIn.map {G' : Type*} [Group G'] (f : G →* G') {H K : Subgroup G}
    (hHK : H.IsPronormalIn K) : (H.map f).IsPronormalIn (K.map f) := by
  refine ⟨map_mono hHK.1, ?_⟩
  rintro x' ⟨x, hx, rfl⟩
  obtain ⟨y, hySup, hyEq⟩ := hHK.2 x hx
  refine ⟨f y, ?_, ?_⟩
  · have hmem : f y ∈ (H ⊔ conj x H).map f := mem_map_of_mem f hySup
    rwa [map_sup, conj_map_hom] at hmem
  · rw [← conj_map_hom, hyEq, conj_map_hom]

/-- The image of a pronormal subgroup under a surjective group homomorphism is pronormal. -/
theorem IsPronormal.map {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) {H : Subgroup G} (hH : H.IsPronormal) :
    (H.map f).IsPronormal := by
  rw [← isPronormalIn_top_iff, ← map_top_of_surjective f hf]
  exact (isPronormalIn_top_iff.mpr hH).map f

/-- A group isomorphism preserves and reflects pronormality. -/
theorem isPronormal_map_mulEquiv_iff {G' : Type*} [Group G'] (e : G ≃* G')
    (H : Subgroup G) : (H.map e.toMonoidHom).IsPronormal ↔ H.IsPronormal := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (f := e.toMonoidHom) e.surjective⟩
  have h1 := h.map (f := e.symm.toMonoidHom) e.symm.surjective
  simpa [Subgroup.map_map] using h1

/-- Every subgroup of index `2` is pronormal. -/
theorem IsPronormal.of_index_eq_two {H : Subgroup G} (hH : H.index = 2) :
    H.IsPronormal :=
  (normal_of_index_eq_two hH).isPronormal

/-- Any overgroup `K` of the normalizer of a pronormal subgroup `H` satisfies the abnormality
condition `x ∈ K ⊔ conj x K` for all `x : G`. -/
theorem IsPronormal.mem_sup_conj_of_normalizer_le {H K : Subgroup G}
    (hH : H.IsPronormal) (hNK : normalizer (H : Set G) ≤ K) (x : G) :
    x ∈ K ⊔ conj x K := by
  have hHK : H ≤ K := le_normalizer.trans hNK
  obtain ⟨y, hySup, hyEq⟩ := hH x
  have hyM : y ∈ K ⊔ conj x K :=
    sup_le_sup hHK (conj_mono hHK) hySup
  have hconj : conj (x⁻¹ * y) H = H := by
    rw [conj_mul, hyEq, conj_inv]
  have hnorm : x⁻¹ * y ∈ K ⊔ conj x K :=
    mem_sup_left (hNK (mem_normalizer_iff_conj_eq.mpr hconj))
  have hmem : y * (x⁻¹ * y)⁻¹ ∈ K ⊔ conj x K :=
    mul_mem hyM (inv_mem hnorm)
  have hx : y * (x⁻¹ * y)⁻¹ = x := by group
  rwa [hx] at hmem

/-- Any overgroup of the normalizer of a pronormal subgroup is pronormal. -/
theorem IsPronormal.of_normalizer_le {H K : Subgroup G} (hH : H.IsPronormal)
    (hNK : normalizer (H : Set G) ≤ K) : K.IsPronormal :=
  fun x ↦ ⟨x, hH.mem_sup_conj_of_normalizer_le hNK x, rfl⟩

/-- The normalizer of a pronormal subgroup is pronormal. -/
theorem IsPronormal.normalizer {H : Subgroup G} (hH : H.IsPronormal) :
    (Subgroup.normalizer (H : Set G)).IsPronormal :=
  hH.of_normalizer_le le_rfl

/-- Any overgroup of the normalizer of a pronormal subgroup is self-normalizing. -/
theorem IsPronormal.normalizer_eq_self_of_normalizer_le {H K : Subgroup G}
    (hH : H.IsPronormal) (hNK : Subgroup.normalizer (H : Set G) ≤ K) :
    Subgroup.normalizer (K : Set G) = K := by
  refine le_antisymm (fun x hx ↦ ?_) le_normalizer
  have hmem := hH.mem_sup_conj_of_normalizer_le hNK x
  rwa [mem_normalizer_iff_conj_eq.mp hx, sup_idem] at hmem

/-- Every maximal subgroup (`IsCoatom`) is pronormal. -/
theorem IsPronormal.of_isCoatom {H : Subgroup G} (hH : IsCoatom H) : H.IsPronormal := by
  intro x
  by_cases hle : conj x H ≤ H
  · have hle' : H ≤ conj x⁻¹ H := by
      simpa using conj_mono (x := x⁻¹) hle
    have hcase : conj x⁻¹ H = H ∨ conj x⁻¹ H = ⊤ :=
      (hH.le_iff.mp hle').symm
    rcases hcase with heq | htop
    · have hconj : conj x H = H := by
        simpa using (congrArg (conj x) heq).symm
      exact ⟨1, one_mem _, by rw [conj_one, hconj]⟩
    · exfalso
      have hHtop : H = ⊤ := by
        have h1 := congrArg (conj x) htop
        simpa [conj_eq_self_of_normal] using h1
      exact hH.1 hHtop
  · have hlt : H < H ⊔ conj x H :=
      lt_of_le_of_ne le_sup_left fun hEq ↦ hle (le_sup_right.trans hEq.symm.le)
    have htop : H ⊔ conj x H = ⊤ := hH.2 _ hlt
    exact ⟨x, htop ▸ mem_top x, rfl⟩

end ClassicalProperties

/-! ### 4. Subnormality and Nilpotent Groups -/

section SubnormalAndNilpotent

variable {G : Type*} [Group G]

private lemma normal_subgroupOf_step_two {H M K : Subgroup G}
    (hHM : H ≤ M) (hMK : M ≤ K) (hN1 : (H.subgroupOf M).Normal)
    (hN2 : (M.subgroupOf K).Normal) (hp : H.IsPronormalIn K) :
    (H.subgroupOf K).Normal := by
  rw [normal_subgroupOf_iff (hHM.trans hMK)]
  intro h g hh hg
  have hconjM : conj g H ≤ M := by
    intro z hz
    rw [mem_conj_iff] at hz
    have hmg := (normal_subgroupOf_iff hMK).mp hN2 (g⁻¹ * z * g) g (hHM hz) hg
    simpa [mul_assoc] using hmg
  obtain ⟨y, hySup, hyEq⟩ := hp.2 g hg
  have hyM : y ∈ M := sup_le hHM hconjM hySup
  have hyH : conj y H = H := by
    ext z
    rw [mem_conj_iff]
    constructor
    · intro hz
      have h1 := (normal_subgroupOf_iff hHM).mp hN1 (y⁻¹ * z * y) y hz hyM
      simpa [mul_assoc] using h1
    · intro hz
      simpa using (normal_subgroupOf_iff hHM).mp hN1 z y⁻¹ hz (M.inv_mem hyM)
  have hgH : conj g H = H := hyEq.symm.trans hyH
  rw [← hgH]
  exact conj_mem_conj hh

private lemma normal_of_pronormal_chain {H : Subgroup G} (hp : H.IsPronormal) :
    ∀ (n : ℕ) (f : ℕ → Subgroup G),
      Monotone f → (∀ i, ((f i).subgroupOf (f (i + 1))).Normal) →
      f 0 = H → f n = ⊤ → H.Normal
  | 0, f, _, _, hf0, hfn => by
    have htop : H = ⊤ := hf0.symm.trans hfn
    rw [htop]
    infer_instance
  | 1, f, _, hf_norm, hf0, hfn => by
    have hN : (H.subgroupOf ⊤).Normal := hf0 ▸ hfn ▸ hf_norm 0
    exact normalizer_eq_top_iff.mp <| top_le_iff.mp <|
      (normal_subgroupOf_iff_le_normalizer le_top).mp hN
  | n + 2, f, hf_mono, hf_norm, hf0, hfn => by
    have hH1 : H ≤ f 1 := hf0 ▸ hf_mono (Nat.zero_le 1)
    have h12 : f 1 ≤ f 2 := hf_mono (Nat.le_succ 1)
    have hN1 : (H.subgroupOf (f 1)).Normal := hf0 ▸ hf_norm 0
    have hN2 : ((f 1).subgroupOf (f 2)).Normal := hf_norm 1
    have hN02 : (H.subgroupOf (f 2)).Normal :=
      normal_subgroupOf_step_two hH1 h12 hN1 hN2 (hp.of_le (hH1.trans h12))
    let g : ℕ → Subgroup G := fun
      | 0 => H
      | i + 1 => f (i + 2)
    have hg_mono : Monotone g := monotone_nat_of_le_succ fun
      | 0 => hH1.trans h12
      | i + 1 => hf_mono (Nat.le_succ (i + 2))
    have hg_norm : ∀ i, ((g i).subgroupOf (g (i + 1))).Normal := fun
      | 0 => hN02
      | i + 1 => hf_norm (i + 2)
    exact normal_of_pronormal_chain hp (n + 1) g hg_mono hg_norm rfl hfn

/-- Every pronormal subnormal subgroup of `G` is normal in `G`. -/
theorem IsPronormal.normal_of_isSubnormal {H : Subgroup G}
    (hp : H.IsPronormal) (hs : H.IsSubnormal) : H.Normal := by
  obtain ⟨n, f, hf_mono, hf_norm, hf0, hfn⟩ := IsSubnormal.isSubnormal_iff.mp hs
  exact normal_of_pronormal_chain hp n f hf_mono hf_norm hf0 hfn

/-- If `H ≤ K` is pronormal in `K` and `H.subgroupOf K` is subnormal in `K`, then
`H.subgroupOf K` is normal in `K`. -/
theorem IsPronormalIn.normal_of_isSubnormal {H K : Subgroup G} (hHK : H ≤ K)
    (hp : H.IsPronormalIn K) (hs : (H.subgroupOf K).IsSubnormal) :
    (H.subgroupOf K).Normal :=
  ((isPronormalIn_iff_subgroupOf hHK).mp hp).normal_of_isSubnormal hs

/-- A subnormal subgroup is pronormal iff it is normal. -/
theorem IsPronormal.iff_normal_of_isSubnormal {H : Subgroup G} (hs : H.IsSubnormal) :
    H.IsPronormal ↔ H.Normal :=
  ⟨fun hp ↦ hp.normal_of_isSubnormal hs, fun hn ↦ hn.isPronormal⟩

private lemma isSubnormal_of_isNilpotent [Group.IsNilpotent G] (H : Subgroup G) :
    H.IsSubnormal := by
  rw [IsSubnormal.isSubnormal_iff]
  refine ⟨Group.nilpotencyClass G, fun i ↦ H ⊔ upperCentralSeries G i,
    fun i j hij ↦ sup_le_sup_left (upperCentralSeries_mono G hij) H, fun i ↦ ?_,
    by simp, by simp⟩
  rw [normal_subgroupOf_iff_le_normalizer
    (sup_le_sup_left (upperCentralSeries_mono G (Nat.le_succ i)) H)]
  refine sup_le (le_sup_left.trans le_normalizer) ?_
  rw [le_normalizer_iff]
  intro g hg x hx
  have hcomm : g * x * g⁻¹ * x⁻¹ ∈ upperCentralSeries G i :=
    mem_upperCentralSeries_succ_iff.mp hg x
  have heq : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
  rw [heq]
  exact mul_mem (mem_sup_right hcomm) hx

/-- In a nilpotent group `G`, a subgroup is pronormal iff it is normal. -/
theorem IsPronormal.normal_iff_of_isNilpotent [Group.IsNilpotent G] {H : Subgroup G} :
    H.IsPronormal ↔ H.Normal :=
  IsPronormal.iff_normal_of_isSubnormal (isSubnormal_of_isNilpotent H)

/-- In a nilpotent intermediate subgroup `K`, `H ≤ K` is pronormal in `K` iff
`H.subgroupOf K` is normal in `K`. -/
theorem IsPronormalIn.normal_subgroupOf_iff_of_isNilpotent {H K : Subgroup G} (hHK : H ≤ K)
    [Group.IsNilpotent K] : H.IsPronormalIn K ↔ (H.subgroupOf K).Normal :=
  (isPronormalIn_iff_subgroupOf hHK).trans IsPronormal.normal_iff_of_isNilpotent

end SubnormalAndNilpotent

/-! ### 5. Concrete Non-Abelian Positive and Negative Witnesses -/

section Witnesses

open Equiv Equiv.Perm

/-- The alternating group `alternatingGroup α` is pronormal in `Equiv.Perm α`. -/
theorem isPronormal_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] :
    (alternatingGroup α).IsPronormal :=
  (alternatingGroup.normal (α := α)).isPronormal

private lemma zpow_eq_one_or_self_of_mul_self {G : Type*} [Group G] {a : G}
    (ha : a * a = 1) (m : ℤ) : a ^ m = 1 ∨ a ^ m = a := by
  have hnat : ∀ n : ℕ, a ^ n = 1 ∨ a ^ n = a := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rcases ih with h | h
      · right; simp [pow_succ, h]
      · left; simp [pow_succ, h, ha]
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rcases hnat (n + 1) with h | h
    · left; simp [zpow_negSucc, h]
    · right; simp [zpow_negSucc, h, hainv]

private def dihedralPermFourCarrier : Subgroup (Perm (Fin 4)) where
  carrier := {g : Perm (Fin 4) | ∀ i : Fin 4, g (i + 2) = g i + 2}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb i := by
    simp only [Set.mem_ofPred_eq, mul_apply] at ha hb ⊢
    rw [hb i, ha (b i)]
  inv_mem' {a} ha i := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    apply a.injective
    have ha1 : a (a⁻¹ (i + 2)) = i + 2 := by
      rw [← mul_apply, mul_inv_cancel, one_apply]
    have ha2 : a (a⁻¹ i + 2) = i + 2 := by
      rw [ha (a⁻¹ i), ← mul_apply, mul_inv_cancel, one_apply]
    exact ha1.trans ha2.symm

private lemma cycle_four_pow_zero (k : ℕ) :
    ((c[0, 1, 2, 3] : Perm (Fin 4)) ^ k) 0 = ⟨k % 4, Nat.mod_lt k (by decide)⟩ := by
  have hstep : ∀ j : Fin 4, (c[0, 1, 2, 3] : Perm (Fin 4)) j = j + 1 :=
    fun j ↦ by fin_cases j <;> decide
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply, ih, hstep]
    exact Fin.ext (by simp [Fin.val_add])

private lemma dihedralPermFour_factor_decomp (g : Perm (Fin 4))
    (hg : g ∈ dihedralPermFourCarrier) :
    let r : Perm (Fin 4) := c[0, 1, 2, 3]
    let s : Perm (Fin 4) := Equiv.swap 1 3
    let k : Fin 4 := g 0
    g = r ^ k.val ∨ g = r ^ k.val * s := by
  intro r s k
  let h : Perm (Fin 4) := (r ^ k.val)⁻¹ * g
  have hr_mem : r ∈ dihedralPermFourCarrier := fun i ↦ by fin_cases i <;> decide
  have hh_mem : h ∈ dihedralPermFourCarrier :=
    dihedralPermFourCarrier.mul_mem
      (dihedralPermFourCarrier.inv_mem (dihedralPermFourCarrier.pow_mem hr_mem _)) hg
  have hh0 : h 0 = 0 := by
    have hk0 : (r ^ k.val) 0 = g 0 := by
      dsimp only [r, k]
      rw [cycle_four_pow_zero]
      exact Fin.ext (Nat.mod_eq_of_lt (g 0).isLt)
    simp only [h, mul_apply, ← hk0, ← mul_apply, inv_mul_cancel, one_apply]
  have hh2 : h 2 = 2 := by simpa [hh0] using hh_mem 0
  have hh1_ne0 : h 1 ≠ 0 := fun h10 ↦ by
    have : (1 : Fin 4) = 0 := h.injective (h10.trans hh0.symm)
    contradiction
  have hh1_ne2 : h 1 ≠ 2 := fun h12 ↦ by
    have : (1 : Fin 4) = 2 := h.injective (h12.trans hh2.symm)
    contradiction
  have hh1 : h 1 = 1 ∨ h 1 = 3 := by
    generalize hy : h 1 = y at hh1_ne0 hh1_ne2
    fin_cases y
    · exact absurd rfl hh1_ne0
    · exact Or.inl (by simp)
    · exact absurd rfl hh1_ne2
    · exact Or.inr (by simp)
  have hg_eq : g = r ^ k.val * h := by dsimp only [h]; group
  rcases hh1 with hh1 | hh1
  · left
    have hh3 : h 3 = 3 := by simpa [hh1] using hh_mem 1
    have hh_one : h = 1 :=
      Perm.ext fun i ↦ by fin_cases i <;> simp [hh0, hh1, hh2, hh3]
    calc
      g = r ^ k.val * h := hg_eq
      _ = r ^ k.val := by rw [hh_one, mul_one]
  · right
    have hh3 : h 3 = 1 := by simpa [hh1] using hh_mem 1
    have hs0 : s 0 = 0 := by decide
    have hs1 : s 1 = 3 := by decide
    have hs2 : s 2 = 2 := by decide
    have hs3 : s 3 = 1 := by decide
    have hh_s : h = s :=
      Perm.ext fun i ↦ by
        fin_cases i <;> simp [hh0, hh1, hh2, hh3, hs0, hs1, hs2, hs3]
    calc
      g = r ^ k.val * h := hg_eq
      _ = r ^ k.val * s := by rw [hh_s]

private lemma closure_dihedralPermFour_eq :
    closure ({Equiv.swap (1 : Fin 4) 3, c[0, 1, 2, 3]} : Set (Perm (Fin 4))) =
      dihedralPermFourCarrier := by
  let s : Perm (Fin 4) := Equiv.swap 1 3
  let r : Perm (Fin 4) := c[0, 1, 2, 3]
  refine le_antisymm ((closure_le _).mpr ?_) fun g hg ↦ ?_
  · rintro x (rfl | rfl) i <;> fin_cases i <;> decide
  · have hr_mem : r ∈ closure ({s, r} : Set (Perm (Fin 4))) :=
      subset_closure (by simp)
    have hs_mem : s ∈ closure ({s, r} : Set (Perm (Fin 4))) :=
      subset_closure (by simp)
    rcases dihedralPermFour_factor_decomp g hg with h | h <;> rw [h]
    · exact pow_mem hr_mem _
    · exact mul_mem (pow_mem hr_mem _) hs_mem

private lemma natCard_dihedralPermFour :
    Nat.card dihedralPermFourCarrier = 8 := by
  let r : Perm (Fin 4) := c[0, 1, 2, 3]
  let s : Perm (Fin 4) := Equiv.swap 1 3
  have hr_mem : r ∈ dihedralPermFourCarrier := fun i ↦ by fin_cases i <;> decide
  have hs_mem : s ∈ dihedralPermFourCarrier := fun i ↦ by fin_cases i <;> decide
  let φ : Fin 4 × Fin 2 → dihedralPermFourCarrier := fun p ↦
    ⟨r ^ p.1.val * if p.2 = 0 then 1 else s,
      dihedralPermFourCarrier.mul_mem (dihedralPermFourCarrier.pow_mem hr_mem _)
        (by split_ifs <;> [exact one_mem _; exact hs_mem])⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have hval : r ^ p1.val * (if p2 = 0 then 1 else s) =
          r ^ q1.val * (if q2 = 0 then 1 else s) :=
        congrArg Subtype.val hpq
      have h0 := congrArg (fun f : Perm (Fin 4) ↦ f 0) hval
      have hs0 : s 0 = 0 := by decide
      have hp0 : (if p2 = 0 then (1 : Perm (Fin 4)) else s) 0 = 0 := by
        split_ifs <;> simp [hs0]
      have hq0 : (if q2 = 0 then (1 : Perm (Fin 4)) else s) 0 = 0 := by
        split_ifs <;> simp [hs0]
      simp only [mul_apply, hp0, hq0] at h0
      dsimp only [r] at h0
      rw [cycle_four_pow_zero, cycle_four_pow_zero] at h0
      have hp1 : p1 = q1 := Fin.ext <| by
        have hv := congrArg Fin.val h0
        simpa [Nat.mod_eq_of_lt p1.isLt, Nat.mod_eq_of_lt q1.isLt] using hv
      have htail : (if p2 = 0 then (1 : Perm (Fin 4)) else s) =
          (if q2 = 0 then 1 else s) :=
        mul_left_cancel (hp1 ▸ hval)
      have hp2 : p2 = q2 := by
        fin_cases p2 <;> fin_cases q2
        · rfl
        · exfalso
          have h1 := congrArg (fun f : Perm (Fin 4) ↦ f 1) htail
          simp [s] at h1
        · exfalso
          have h1 := congrArg (fun f : Perm (Fin 4) ↦ f 1) htail
          simp [s] at h1
        · rfl
      exact Prod.ext hp1 hp2
    · rcases dihedralPermFour_factor_decomp g hg with h | h
      · refine ⟨(g 0, 0), Subtype.ext ?_⟩
        dsimp only [φ]
        simp only [↓reduceIte, mul_one]
        exact h.symm
      · refine ⟨(g 0, 1), Subtype.ext ?_⟩
        dsimp only [φ]
        simp only [one_ne_zero, ↓reduceIte]
        exact h.symm
  rw [← Nat.card_eq_of_bijective φ hφ_bij, Nat.card_prod, Nat.card_fin, Nat.card_fin]

/-- In `Equiv.Perm (Fin 4)`, the $8$-element Sylow $2$-subgroup
`closure {Equiv.swap 1 3, c[0, 1, 2, 3]}` has index `3`, is pronormal, and is not normal. -/
theorem permFinFour_dihedral_witness :
    let D : Subgroup (Perm (Fin 4)) := closure {Equiv.swap 1 3, c[0, 1, 2, 3]}
    Nat.card D = 8 ∧ D.index = 3 ∧ D.IsPronormal ∧ ¬ D.Normal := by
  intro D
  have hD_eq : D = dihedralPermFourCarrier := closure_dihedralPermFour_eq
  have hcard : Nat.card D = 8 := hD_eq ▸ natCard_dihedralPermFour
  have hmul : D.index * Nat.card D = Nat.card (Perm (Fin 4)) := D.index_mul_card
  have hperm : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  rw [hcard, hperm] at hmul
  have hidx : D.index = 3 := by omega
  have hprn : D.IsPronormal :=
    IsPronormal.of_isCoatom (isCoatom_of_index_prime (hidx ▸ by decide))
  have hnot_norm : ¬ D.Normal := by
    intro hN
    have hs_mem : Equiv.swap (1 : Fin 4) 3 ∈ D :=
      subset_closure (by simp)
    let w : Perm (Fin 4) :=
      Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 3 * (Equiv.swap (0 : Fin 4) 1)⁻¹
    have hw_mem : w ∈ D := hN.conj_mem _ hs_mem _
    rw [hD_eq] at hw_mem
    have h0 := hw_mem 0
    have hneq : w (0 + 2) ≠ w 0 + 2 := by decide
    exact hneq h0
  exact ⟨hcard, hidx, hprn, hnot_norm⟩

/-- In `Equiv.Perm (Fin 4)`, the order-$2$ subgroup
`zpowers (Equiv.swap 0 1 * Equiv.swap 2 3)` is not pronormal. -/
theorem not_isPronormal_zpowers_permFinFour :
    ¬ (zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)).IsPronormal := by
  let a : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let b : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let x : Perm (Fin 4) := Equiv.swap 1 2
  let K : Subgroup (Perm (Fin 4)) := zpowers a
  intro hK
  have hxax : x * a * x⁻¹ = b := by decide
  have ha2 : a * a = 1 := by decide
  have hab : a * b = b * a := by decide
  have hconj_x : conj x K = zpowers b := by
    dsimp only [K]
    rw [conj_def, zpowers_eq_closure, zpowers_eq_closure, MonoidHom.map_closure,
      Set.image_singleton, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hxax]
  have hsup_le : K ⊔ conj x K ≤ centralizer {b} := by
    rw [hconj_x]
    refine sup_le (zpowers_le.mpr ?_) (zpowers_le.mpr ?_)
    · exact mem_centralizer_singleton_iff.mpr hab
    · exact mem_centralizer_singleton_iff.mpr rfl
  obtain ⟨y, hySup, hyEq⟩ := hK x
  have hy_cent : y ∈ centralizer {b} := hsup_le hySup
  have hyinv_comm : y⁻¹ * b * y = b := by
    have hcomm : y⁻¹ * b = b * y⁻¹ :=
      mem_centralizer_singleton_iff.mp (inv_mem hy_cent)
    rw [hcomm, mul_assoc, inv_mul_cancel, mul_one]
  have hb_in_conj : b ∈ conj y K := by
    rw [hyEq, hconj_x]
    exact mem_zpowers b
  rw [mem_conj_iff, hyinv_comm] at hb_in_conj
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hb_in_conj
  rcases zpow_eq_one_or_self_of_mul_self ha2 n with h1 | h1
  · exact absurd (h1 ▸ hn) (by decide)
  · exact absurd (h1 ▸ hn) (by decide)

/-- In the nilpotent non-abelian group `DihedralGroup 4`, the reflection subgroup
`zpowers (DihedralGroup.sr 0)` is neither normal nor pronormal. -/
theorem not_isPronormal_zpowers_sr_dihedralFour :
    ¬ (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).IsPronormal := by
  have hp : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [DihedralGroup.nat_card]
    decide
  have hnil : Group.IsNilpotent (DihedralGroup 4) := hp.isNilpotent
  rw [IsPronormal.normal_iff_of_isNilpotent]
  intro hN
  have hmem :
      DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ ∈
        zpowers (DihedralGroup.sr 0 : DihedralGroup 4) :=
    hN.conj_mem _ (mem_zpowers _) _
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hmem
  have hsq : (DihedralGroup.sr 0 : DihedralGroup 4) * DihedralGroup.sr 0 = 1 :=
    DihedralGroup.sr_mul_self 0
  rcases zpow_eq_one_or_self_of_mul_self hsq n with h1 | h1
  · exact absurd (h1 ▸ hn) (by decide)
  · exact absurd (h1 ▸ hn) (by decide)

end Witnesses

end Subgroup
