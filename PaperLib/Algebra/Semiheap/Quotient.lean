module

public import PaperLib.Algebra.Semiheap.Basic

/-!
# Mal'cev Characterization of Heaps, Sub-Heap Relations, and Quotient Heaps

This module develops the outer-associative Mal'cev characterization of heaps and the congruence
and quotient theory of sub-heaps following Prüfer (1924) and Brzeziński, *J. Pure Appl. Algebra*
224 (2020), §2:
- **Mal'cev characterization of heaps (`Heap.ofAssocMalcev`,
  `Heap.exists_heap_iff_assoc_malcev`)**: any ternar `(H, ⁅-, -, -⁆)` satisfying outer ternary
  associativity `⁅v, w, ⁅x, y, z⁆⁆ = ⁅⁅v, w, x⁆, y, z⁆` together with the left and right Mal'cev
  identities `⁅x, x, y⁆ = y` and `⁅y, x, x⁆ = y` automatically satisfies Vagner's middle
  skew-associativity `⁅⁅a, b, c⁆, d, e⁆ = ⁅a, ⁅d, c, b⁆, e⁆` and hence forms a `Heap`.
- **Sub-heap equivalence relation (`Subsemiheap.rel`, `Subsemiheap.setoid`)**: for any sub-heap
  `B : Subsemiheap H` of a heap `H`, `B.rel a₁ a₂` (`∃ b ∈ B, ⁅a₁, a₂, b⁆ ∈ B`) is independent of
  the witness `b ∈ B` (`rel_iff_forall`), admits the coset factorization `a₂ = ⁅b', b, a₁⁆`
  (`rel_iff_exists_br_eq`), is symmetric and transitive on `H` and reflexive whenever `B` is
  nonempty (`setoid`), and recovers `B` as the equivalence class of every `b ∈ B`
  (`equivClass_eq_carrier`, `equivClass_right_eq_carrier`).
- **Normal sub-heaps (`Subsemiheap.IsNormal`)**: a sub-heap `B` is normal if
  `⁅x, b₁, ⁅b₂, x, b₁⁆⁆ ∈ B` for all `x : H` and `b₁, b₂ ∈ B`. Normality holds automatically in
  abelian heaps (`isNormal_of_isAbelian`, `instIsNormalOfIsAbelian`), pulls back along arbitrary
  ternar homomorphisms (`IsNormal.comap`), and is equivalent both to full ternary congruence of
  `B.rel` (`IsNormal.br_rel`, `isNormal_iff_br_rel`) and, for nonempty `B`, to right-coset
  factorization `a₂ = ⁅a₁, b', b⁆` (`IsNormal.rel_iff_exists_br_eq_right`,
  `isNormal_iff_rel_iff_exists_br_eq_right`).
- **Quotient heaps and universal property (`Subsemiheap.Quotient`)**: for any nonempty normal
  sub-heap `B`, `B.Quotient hB` inherits a canonical `Heap` structure (abelian when `H` is
  abelian) such that `Quotient.mkHom B hB : TernarHom H (B.Quotient hB)` is surjective and
  satisfies the universal property `Quotient.lift` / `Quotient.liftEquiv` for ternar homomorphisms
  constant on `B.rel` (equivalently, for heap codomains, constant on `B`;
  `Quotient.rel_imp_map_eq_iff`).
- **Concrete witnesses**: parity quotient of `Int.subAddHeap` by `Subsemiheap.intEvenSubheap`,
  normal translation sub-heap `Subsemiheap.dihedralTransSubheap` of the non-abelian dihedral heap
  `Int.dihedralHeap` with nontrivial quotient, and non-normal reflection sub-heap
  `Subsemiheap.dihedralReflSubheap` (`Subsemiheap.exists_not_isNormal`).

All declarations are proved under standard Lean axioms.

## Main declarations

- `Heap.ofAssocMalcev`, `Heap.ofAssocMalcev_br`, `Heap.exists_heap_iff_assoc_malcev`.
- `Subsemiheap.rel`, `Subsemiheap.rel_def`, `Subsemiheap.rel_br_mem`,
  `Subsemiheap.rel_iff_forall`, `Subsemiheap.rel_iff_exists_br_eq`, `Subsemiheap.rel_refl`,
  `Subsemiheap.rel_symm`, `Subsemiheap.rel_trans`, `Subsemiheap.setoid`,
  `Subsemiheap.equivClass_eq_carrier`, `Subsemiheap.equivClass_right_eq_carrier`.
- `Subsemiheap.IsNormal`, `Subsemiheap.isNormal_of_isAbelian`,
  `Subsemiheap.instIsNormalOfIsAbelian`, `Subsemiheap.IsNormal.br_rel`,
  `Subsemiheap.isNormal_iff_br_rel`, `Subsemiheap.IsNormal.rel_iff_exists_br_eq_right`,
  `Subsemiheap.isNormal_iff_rel_iff_exists_br_eq_right`, `Subsemiheap.IsNormal.comap`.
- `Subsemiheap.Quotient`, `Subsemiheap.Quotient.mk`, `Subsemiheap.Quotient.instHeap`,
  `Subsemiheap.Quotient.instIsAbelian`, `Subsemiheap.Quotient.mk_br`,
  `Subsemiheap.Quotient.mkHom`, `Subsemiheap.Quotient.rel_imp_map_eq_iff`,
  `Subsemiheap.Quotient.lift`, `Subsemiheap.Quotient.liftEquiv`.
- `Subsemiheap.intEvenSubheap`, `Subsemiheap.dihedralTransSubheap`,
  `Subsemiheap.dihedralReflSubheap`, `Subsemiheap.exists_not_isNormal`.

## References

* Tarik Anowar, Ripan Saha, Sayan Thokdar, *Nilpotency and Engel-Type Theorems for Lie
  Affgebras*, arXiv:2608.15190 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Section 1: Mal'cev Characterization of Heaps -/

namespace Heap

/-- Constructs a `Heap` on any ternar `H` satisfying outer ternary associativity
`⁅v, w, ⁅x, y, z⁆⁆ = ⁅⁅v, w, x⁆, y, z⁆` and the two-sided Mal'cev identities `⁅x, x, y⁆ = y` and
`⁅y, x, x⁆ = y`, deriving middle skew-associativity `⁅⁅a, b, c⁆, d, e⁆ = ⁅a, ⁅d, c, b⁆, e⁆`
equationally. -/
@[instance_reducible]
def ofAssocMalcev {H : Type*} [Ternar H]
    (hassoc : ∀ v w x y z : H,
      Ternar.br v w (Ternar.br x y z) = Ternar.br (Ternar.br v w x) y z)
    (hleft : ∀ x y : H, Ternar.br x x y = y)
    (hright : ∀ x y : H, Ternar.br y x x = y) : Heap H where
  br_assoc_left a b c d e := by
    let u := Ternar.br d c b
    have ha : a = Ternar.br (Ternar.br a u d) c b :=
      (hright u a).symm.trans (hassoc a u d c b)
    have habc : Ternar.br a b c = Ternar.br a u d :=
      calc Ternar.br a b c
        _ = Ternar.br (Ternar.br (Ternar.br a u d) c b) b c :=
            congrArg (fun x ↦ Ternar.br x b c) ha
        _ = Ternar.br (Ternar.br a u d) c (Ternar.br b b c) := (hassoc _ c b b c).symm
        _ = Ternar.br (Ternar.br a u d) c c := by rw [hleft b c]
        _ = Ternar.br a u d := hright c _
    calc Ternar.br (Ternar.br a b c) d e
      _ = Ternar.br (Ternar.br a u d) d e := by rw [habc]
      _ = Ternar.br a u (Ternar.br d d e) := (hassoc a u d d e).symm
      _ = Ternar.br a u e := by rw [hleft d e]
  br_assoc_right a b c d e := (hassoc a b c d e).symm
  br_self_left := hleft
  br_self_right := hright

@[simp]
theorem ofAssocMalcev_br {H : Type*} [Ternar H]
    (hassoc : ∀ v w x y z : H,
      Ternar.br v w (Ternar.br x y z) = Ternar.br (Ternar.br v w x) y z)
    (hleft : ∀ x y : H, Ternar.br x x y = y)
    (hright : ∀ x y : H, Ternar.br y x x = y) (a b c : H) :
    @Ternar.br H (ofAssocMalcev hassoc hleft hright).toTernar a b c = Ternar.br a b c := by rfl

/-- A `Ternar` structure on `H` extends to a `Heap` structure iff it satisfies outer ternary
associativity together with the left and right Mal'cev laws. -/
theorem exists_heap_iff_assoc_malcev {H : Type*} [inst : Ternar H] :
    (∃ h : Heap H, h.toTernar = inst) ↔
      (∀ v w x y z : H,
        Ternar.br v w (Ternar.br x y z) = Ternar.br (Ternar.br v w x) y z) ∧
      (∀ x y : H, Ternar.br x x y = y) ∧
      (∀ x y : H, Ternar.br y x x = y) := by
  refine ⟨?_, fun ⟨hassoc, hleft, hright⟩ ↦ ⟨ofAssocMalcev hassoc hleft hright, by rfl⟩⟩
  rintro ⟨h, rfl⟩
  exact ⟨fun v w x y z ↦ (@Semiheap.br_assoc_right H h.toSemiheap v w x y z).symm,
    @Heap.br_self_left H h, @Heap.br_self_right H h⟩

end Heap

/-! ### Section 2: Sub-Heap Equivalence Relation -/

namespace Subsemiheap

section Rel

variable {H : Type*} [Heap H] (B : Subsemiheap H)

/-- Sub-heap relation induced by a subsemiheap `B` of a heap `H`: `a₁` and `a₂` are related iff
`⁅a₁, a₂, b⁆ ∈ B` for some `b ∈ B`. -/
def rel (a₁ a₂ : H) : Prop := ∃ b ∈ B, Ternar.br a₁ a₂ b ∈ B

/-- Definitional unfolding of `Subsemiheap.rel`. -/
theorem rel_def (a₁ a₂ : H) : B.rel a₁ a₂ ↔ ∃ b ∈ B, Ternar.br a₁ a₂ b ∈ B := by rfl

/-- Any witness of `B.rel a₁ a₂` certifies that `(B : Set H)` is nonempty. -/
theorem rel_nonempty {a₁ a₂ : H} (h : B.rel a₁ a₂) : (B : Set H).Nonempty :=
  let ⟨b, hb, _⟩ := h; ⟨b, hb⟩

/-- If `B.rel a₁ a₂`, then `⁅a₁, a₂, b⁆ ∈ B` for *every* `b ∈ B`. -/
theorem rel_br_mem {a₁ a₂ b : H} (h : B.rel a₁ a₂) (hb : b ∈ B) :
    Ternar.br a₁ a₂ b ∈ B := by
  obtain ⟨b₀, hb₀, h₀⟩ := h
  have hmem : Ternar.br (Ternar.br a₁ a₂ b₀) b₀ b ∈ B := B.br_mem h₀ hb₀ hb
  rwa [Semiheap.br_assoc_right, Heap.br_self_left] at hmem

/-- For a nonempty sub-heap `B`, `B.rel a₁ a₂` holds iff `⁅a₁, a₂, b⁆ ∈ B` for all `b ∈ B`. -/
theorem rel_iff_forall (hB : (B : Set H).Nonempty) {a₁ a₂ : H} :
    B.rel a₁ a₂ ↔ ∀ b ∈ B, Ternar.br a₁ a₂ b ∈ B :=
  ⟨fun h _ hb ↦ B.rel_br_mem h hb, fun h ↦ let ⟨b₀, hb₀⟩ := hB; ⟨b₀, hb₀, h b₀ hb₀⟩⟩

/-- Reflexivity of `Subsemiheap.rel` when `B` is nonempty. -/
theorem rel_refl (hB : (B : Set H).Nonempty) (a : H) : B.rel a a :=
  let ⟨b, hb⟩ := hB; ⟨b, hb, by simpa using hb⟩

/-- Symmetry of `Subsemiheap.rel`. -/
theorem rel_symm {a₁ a₂ : H} (h : B.rel a₁ a₂) : B.rel a₂ a₁ := by
  obtain ⟨b, hb, hab⟩ := h
  have hmem : Ternar.br b (Ternar.br a₁ a₂ b) b ∈ B := B.br_mem hb hab hb
  rw [Semiheap.br_assoc_mid_right, Heap.br_self_left] at hmem
  exact ⟨b, hb, hmem⟩

/-- Symmetry equivalence for `Subsemiheap.rel`. -/
theorem rel_comm {a₁ a₂ : H} : B.rel a₁ a₂ ↔ B.rel a₂ a₁ := ⟨B.rel_symm, B.rel_symm⟩

/-- Transitivity of `Subsemiheap.rel`. -/
theorem rel_trans {a₁ a₂ a₃ : H} (h₁₂ : B.rel a₁ a₂) (h₂₃ : B.rel a₂ a₃) :
    B.rel a₁ a₃ := by
  obtain ⟨b, hb, h₁⟩ := h₁₂
  have hmem : Ternar.br (Ternar.br a₁ a₂ b) b (Ternar.br a₂ a₃ b) ∈ B :=
    B.br_mem h₁ hb (B.rel_br_mem h₂₃ hb)
  rw [Semiheap.br_assoc_right, Heap.br_self_left, ← Semiheap.br_assoc_right,
    Heap.br_self_right] at hmem
  exact ⟨b, hb, hmem⟩

/-- Coset factorization of `Subsemiheap.rel`: for a nonempty sub-heap `B`, `B.rel a₁ a₂` holds
iff for every `b ∈ B` there exists `b' ∈ B` such that `a₂ = ⁅b', b, a₁⁆`. -/
theorem rel_iff_exists_br_eq (hB : (B : Set H).Nonempty) {a₁ a₂ : H} :
    B.rel a₁ a₂ ↔ ∀ b ∈ B, ∃ b' ∈ B, a₂ = Ternar.br b' b a₁ := by
  refine ⟨fun h b hb ↦ ⟨Ternar.br a₂ a₁ b, B.rel_br_mem (B.rel_symm h) hb, ?_⟩, fun h ↦ ?_⟩
  · rw [Semiheap.br_assoc_right, Heap.br_self_left, Heap.br_self_right]
  · obtain ⟨b, hb⟩ := hB
    obtain ⟨b', hb', rfl⟩ := h b hb
    exact B.rel_symm ⟨b, hb, by simpa [Semiheap.br_assoc_right] using hb'⟩

/-- Equivalence relation (`Setoid H`) associated to a nonempty sub-heap `B`. -/
def setoid (hB : (B : Set H).Nonempty) : Setoid H where
  r := B.rel
  iseqv := ⟨B.rel_refl hB, B.rel_symm, B.rel_trans⟩

@[simp]
theorem setoid_r_iff (hB : (B : Set H).Nonempty) {a₁ a₂ : H} :
    (B.setoid hB).r a₁ a₂ ↔ B.rel a₁ a₂ := by rfl

/-- For any `b ∈ B`, the left equivalence class `{x : H | B.rel x b}` coincides with
`(B : Set H)`. -/
theorem equivClass_eq_carrier {b : H} (hb : b ∈ B) :
    {x : H | B.rel x b} = (B : Set H) := by
  ext x
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun h ↦ by simpa using B.rel_br_mem h hb, fun hx ↦ ⟨b, hb, by simpa using hx⟩⟩

/-- For any `b ∈ B`, the right equivalence class `{x : H | B.rel b x}` coincides with
`(B : Set H)`. -/
theorem equivClass_right_eq_carrier {b : H} (hb : b ∈ B) :
    {x : H | B.rel b x} = (B : Set H) := by
  ext x
  simp only [Set.mem_ofPred_eq, B.rel_comm (a₁ := b) (a₂ := x)]
  exact Set.ext_iff.mp (B.equivClass_eq_carrier hb) x

/-- Left-slot congruence of `Subsemiheap.rel` holds unconditionally for every sub-heap `B`. -/
theorem rel_br_left {a₁ a₁' : H} (h : B.rel a₁ a₁') (y z : H) :
    B.rel (Ternar.br a₁ y z) (Ternar.br a₁' y z) := by
  obtain ⟨b, hb, hab⟩ := h
  have heq : Ternar.br (Ternar.br a₁ y z) (Ternar.br a₁' y z) b = Ternar.br a₁ a₁' b :=
    calc Ternar.br (Ternar.br a₁ y z) (Ternar.br a₁' y z) b
      _ = Ternar.br (Ternar.br a₁ y z) z (Ternar.br y a₁' b) :=
          Semiheap.br_assoc_mid_right _ _ _ _ _
      _ = Ternar.br a₁ y (Ternar.br z z (Ternar.br y a₁' b)) :=
          Semiheap.br_assoc_right _ _ _ _ _
      _ = Ternar.br (Ternar.br a₁ y y) a₁' b := by
          rw [Heap.br_self_left, ← Semiheap.br_assoc_right]
      _ = Ternar.br a₁ a₁' b := by rw [Heap.br_self_right]
  exact ⟨b, hb, heq.symm ▸ hab⟩

end Rel

/-! ### Section 3: Normal Sub-Heaps and Congruence Characterizations -/

/-- A sub-heap `B` of a heap `H` is *normal* if `⁅x, b₁, ⁅b₂, x, b₁⁆⁆ ∈ B` for all `x : H` and
`b₁, b₂ ∈ B` (equivalently, `B` is closed under conjugation in `Heap.toGroup b₁`). -/
class IsNormal {H : Type*} [Heap H] (B : Subsemiheap H) : Prop where
  /-- Closure under heap conjugation `⁅x, b₁, ⁅b₂, x, b₁⁆⁆ ∈ B`. -/
  conj_mem : ∀ (x : H) {b₁ b₂ : H}, b₁ ∈ B → b₂ ∈ B →
    Ternar.br x b₁ (Ternar.br b₂ x b₁) ∈ B

section Normal

variable {H : Type*} [Heap H]

/-- Definitional characterization of `Subsemiheap.IsNormal`. -/
theorem isNormal_def (B : Subsemiheap H) :
    B.IsNormal ↔
      ∀ (x : H), ∀ b₁ ∈ B, ∀ b₂ ∈ B, Ternar.br x b₁ (Ternar.br b₂ x b₁) ∈ B :=
  ⟨fun h x _ hb₁ _ hb₂ ↦ h.conj_mem x hb₁ hb₂,
   fun h ↦ ⟨fun x {_ _} hb₁ hb₂ ↦ h x _ hb₁ _ hb₂⟩⟩

/-- Equivalence characterization of `Subsemiheap.IsNormal`. -/
@[grind =]
theorem isNormal_iff {B : Subsemiheap H} :
    B.IsNormal ↔
      ∀ (x : H), ∀ b₁ ∈ B, ∀ b₂ ∈ B, Ternar.br x b₁ (Ternar.br b₂ x b₁) ∈ B :=
  isNormal_def B

/-- Every sub-heap of an abelian heap is normal, since `⁅x, b₁, ⁅b₂, x, b₁⁆⁆ = b₂`. -/
theorem isNormal_of_isAbelian [Semiheap.IsAbelian H] (B : Subsemiheap H) : B.IsNormal where
  conj_mem x {b₁ b₂} _ hb₂ := by
    have heq : Ternar.br x b₁ (Ternar.br b₂ x b₁) = b₂ :=
      calc Ternar.br x b₁ (Ternar.br b₂ x b₁)
        _ = Ternar.br x b₁ (Ternar.br b₁ x b₂) := by rw [Semiheap.IsAbelian.br_comm b₂ x b₁]
        _ = Ternar.br x (Ternar.br x b₁ b₁) b₂ := (Semiheap.br_assoc_mid_right x b₁ b₁ x b₂).symm
        _ = b₂ := by simp
    rwa [heq]

/-- Automatic synthesis of `Subsemiheap.IsNormal` in abelian heaps. -/
instance instIsNormalOfIsAbelian [Semiheap.IsAbelian H] (B : Subsemiheap H) : B.IsNormal :=
  isNormal_of_isAbelian B

/-- The empty sub-heap `⊥` is vacuously normal. -/
instance instIsNormalBot : (⊥ : Subsemiheap H).IsNormal where
  conj_mem _ {_ _} hb₁ _ := False.elim hb₁

/-- The full sub-heap `⊤` is normal. -/
instance instIsNormalTop : (⊤ : Subsemiheap H).IsNormal where
  conj_mem _ {_ _} _ _ := trivial

/-- Binary intersection of normal sub-heaps is normal. -/
instance instIsNormalInf (B₁ B₂ : Subsemiheap H) [B₁.IsNormal] [B₂.IsNormal] :
    (B₁ ⊓ B₂).IsNormal where
  conj_mem x {_ _} hb₁ hb₂ :=
    ⟨IsNormal.conj_mem x hb₁.1 hb₂.1, IsNormal.conj_mem x hb₁.2 hb₂.2⟩

/-- Preimages of normal sub-heaps along ternar homomorphisms are normal. -/
theorem IsNormal.comap {K : Type*} [Heap K] (f : TernarHom H K) (C : Subsemiheap K)
    [C.IsNormal] : (C.comap f).IsNormal where
  conj_mem x {_ _} hb₁ hb₂ := by
    simp only [mem_comap, TernarHom.map_br]
    exact IsNormal.conj_mem (f x) hb₁ hb₂

/-- Instance form of `Subsemiheap.IsNormal.comap`. -/
instance instIsNormalComap {K : Type*} [Heap K] (f : TernarHom H K) (C : Subsemiheap K)
    [C.IsNormal] : (C.comap f).IsNormal :=
  IsNormal.comap f C

private theorem rel_br_mid_of_isNormal (B : Subsemiheap H) [B.IsNormal] (x : H) {a₂ a₂' : H}
    (h : B.rel a₂ a₂') (z : H) :
    B.rel (Ternar.br x a₂ z) (Ternar.br x a₂' z) := by
  have ⟨b, hb, _⟩ := h
  have hc : Ternar.br a₂' a₂ b ∈ B := B.rel_br_mem (B.rel_symm h) hb
  let u := Ternar.br x a₂ b
  have hconj : Ternar.br u b (Ternar.br (Ternar.br a₂' a₂ b) u b) ∈ B :=
    IsNormal.conj_mem u hb hc
  have hinner : Ternar.br (Ternar.br a₂' a₂ b) u b = Ternar.br a₂' x b :=
    calc Ternar.br (Ternar.br a₂' a₂ b) (Ternar.br x a₂ b) b
      _ = Ternar.br (Ternar.br a₂' a₂ b) b (Ternar.br a₂ x b) :=
          Semiheap.br_assoc_mid_right _ _ _ _ _
      _ = Ternar.br a₂' a₂ (Ternar.br b b (Ternar.br a₂ x b)) :=
          Semiheap.br_assoc_right _ _ _ _ _
      _ = Ternar.br (Ternar.br a₂' a₂ a₂) x b := by
          rw [Heap.br_self_left, ← Semiheap.br_assoc_right]
      _ = Ternar.br a₂' x b := by rw [Heap.br_self_right]
  have houter : Ternar.br (Ternar.br x a₂ z) (Ternar.br x a₂' z) b =
      Ternar.br u b (Ternar.br (Ternar.br a₂' a₂ b) u b) := by
    rw [hinner]
    calc Ternar.br (Ternar.br x a₂ z) (Ternar.br x a₂' z) b
      _ = Ternar.br (Ternar.br x a₂ z) z (Ternar.br a₂' x b) :=
          Semiheap.br_assoc_mid_right _ _ _ _ _
      _ = Ternar.br x a₂ (Ternar.br z z (Ternar.br a₂' x b)) :=
          Semiheap.br_assoc_right _ _ _ _ _
      _ = Ternar.br x a₂ (Ternar.br b b (Ternar.br a₂' x b)) := by simp
      _ = Ternar.br (Ternar.br x a₂ b) b (Ternar.br a₂' x b) :=
          (Semiheap.br_assoc_right _ _ _ _ _).symm
  exact ⟨b, hb, houter.symm ▸ hconj⟩

private theorem rel_br_right_of_isNormal (B : Subsemiheap H) [B.IsNormal] (x y : H) {a₃ a₃' : H}
    (h : B.rel a₃ a₃') :
    B.rel (Ternar.br x y a₃) (Ternar.br x y a₃') := by
  obtain ⟨b, hb, hc⟩ := h
  let u := Ternar.br x y b
  have hconj : Ternar.br u b (Ternar.br (Ternar.br a₃ a₃' b) u b) ∈ B :=
    IsNormal.conj_mem u hb hc
  have hinner : Ternar.br (Ternar.br a₃ a₃' b) u b = Ternar.br a₃ a₃' (Ternar.br y x b) :=
    calc Ternar.br (Ternar.br a₃ a₃' b) (Ternar.br x y b) b
      _ = Ternar.br a₃ a₃' (Ternar.br b (Ternar.br x y b) b) :=
          Semiheap.br_assoc_right _ _ _ _ _
      _ = Ternar.br a₃ a₃' (Ternar.br b b (Ternar.br y x b)) := by
          rw [Semiheap.br_assoc_mid_right]
      _ = Ternar.br a₃ a₃' (Ternar.br y x b) := by rw [Heap.br_self_left]
  have houter : Ternar.br (Ternar.br x y a₃) (Ternar.br x y a₃') b =
      Ternar.br u b (Ternar.br (Ternar.br a₃ a₃' b) u b) := by
    rw [hinner]
    calc Ternar.br (Ternar.br x y a₃) (Ternar.br x y a₃') b
      _ = Ternar.br (Ternar.br x y a₃) a₃' (Ternar.br y x b) :=
          Semiheap.br_assoc_mid_right _ _ _ _ _
      _ = Ternar.br x y (Ternar.br a₃ a₃' (Ternar.br y x b)) :=
          Semiheap.br_assoc_right _ _ _ _ _
      _ = Ternar.br x y (Ternar.br b b (Ternar.br a₃ a₃' (Ternar.br y x b))) := by simp
      _ = Ternar.br (Ternar.br x y b) b (Ternar.br a₃ a₃' (Ternar.br y x b)) :=
          (Semiheap.br_assoc_right _ _ _ _ _).symm
  exact ⟨b, hb, houter.symm ▸ hconj⟩

/-- If `B` is a normal sub-heap of `H`, then `B.rel` is a congruence for `Ternar.br`. -/
theorem IsNormal.br_rel (B : Subsemiheap H) [B.IsNormal] {a₁ a₁' a₂ a₂' a₃ a₃' : H}
    (h₁ : B.rel a₁ a₁') (h₂ : B.rel a₂ a₂') (h₃ : B.rel a₃ a₃') :
    B.rel (Ternar.br a₁ a₂ a₃) (Ternar.br a₁' a₂' a₃') :=
  B.rel_trans (B.rel_br_left h₁ a₂ a₃)
    (B.rel_trans (rel_br_mid_of_isNormal B a₁' h₂ a₃) (rel_br_right_of_isNormal B a₁' a₂' h₃))

/-- A sub-heap `B` is normal iff `B.rel` is a congruence for `Ternar.br`. -/
theorem isNormal_iff_br_rel (B : Subsemiheap H) :
    B.IsNormal ↔
      ∀ ⦃a₁ a₁' a₂ a₂' a₃ a₃' : H⦄, B.rel a₁ a₁' → B.rel a₂ a₂' → B.rel a₃ a₃' →
        B.rel (Ternar.br a₁ a₂ a₃) (Ternar.br a₁' a₂' a₃') := by
  refine ⟨fun _ _ _ _ _ _ _ h₁ h₂ h₃ ↦ IsNormal.br_rel B h₁ h₂ h₃,
    fun hcong ↦ ⟨fun x {b₁ b₂} hb₁ hb₂ ↦ ?_⟩⟩
  have hB : (B : Set H).Nonempty := ⟨b₁, hb₁⟩
  have hrel : B.rel (Ternar.br x b₁ b₁) (Ternar.br x b₂ b₁) :=
    hcong (B.rel_refl hB x) ⟨b₁, hb₁, B.br_mem hb₁ hb₂ hb₁⟩ (B.rel_refl hB b₁)
  have hmem : Ternar.br (Ternar.br x b₁ b₁) (Ternar.br x b₂ b₁) b₁ ∈ B := B.rel_br_mem hrel hb₁
  rwa [Heap.br_self_right, Semiheap.br_assoc_mid_right] at hmem

/-- For a nonempty normal sub-heap `B`, `B.rel a₁ a₂` holds iff for every `b ∈ B` there exists
`b' ∈ B` such that `a₂ = ⁅a₁, b', b⁆`. -/
theorem IsNormal.rel_iff_exists_br_eq_right (B : Subsemiheap H) [B.IsNormal]
    (hB : (B : Set H).Nonempty) {a₁ a₂ : H} :
    B.rel a₁ a₂ ↔ ∀ b ∈ B, ∃ b' ∈ B, a₂ = Ternar.br a₁ b' b := by
  refine ⟨fun h b hb ↦ ?_, fun h ↦ ?_⟩
  · have hB' : (B : Set H).Nonempty := ⟨b, hb⟩
    have hrel : B.rel (Ternar.br b a₂ a₁) (Ternar.br b a₁ a₁) :=
      IsNormal.br_rel B (B.rel_refl hB' b) (B.rel_symm h) (B.rel_refl hB' a₁)
    rw [Heap.br_self_right] at hrel
    refine ⟨Ternar.br b a₂ a₁, Set.ext_iff.mp (B.equivClass_eq_carrier hb) _ |>.mp hrel, ?_⟩
    rw [Semiheap.br_assoc_mid_right, Heap.br_self_left, Heap.br_self_right]
  · obtain ⟨b, hb⟩ := hB
    obtain ⟨b', hb', rfl⟩ := h b hb
    have hB' : (B : Set H).Nonempty := ⟨b, hb⟩
    have hrel : B.rel (Ternar.br a₁ b b) (Ternar.br a₁ b' b) :=
      IsNormal.br_rel B (B.rel_refl hB' a₁) ⟨b, hb, B.br_mem hb hb' hb⟩ (B.rel_refl hB' b)
    rwa [Heap.br_self_right] at hrel

/-- A nonempty sub-heap `B` is normal iff `B.rel` agrees with the right-coset factorization
`∀ b ∈ B, ∃ b' ∈ B, a₂ = ⁅a₁, b', b⁆`. -/
theorem isNormal_iff_rel_iff_exists_br_eq_right (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) :
    B.IsNormal ↔
      ∀ a₁ a₂ : H, B.rel a₁ a₂ ↔ ∀ b ∈ B, ∃ b' ∈ B, a₂ = Ternar.br a₁ b' b := by
  refine ⟨fun _ a₁ a₂ ↦ IsNormal.rel_iff_exists_br_eq_right B hB,
    fun hr ↦ ⟨fun x {b₁ b₂} hb₁ hb₂ ↦ ?_⟩⟩
  have hrel : B.rel (Ternar.br x b₁ b₂) x := by
    refine (hr (Ternar.br x b₁ b₂) x).mpr fun b hb ↦
      ⟨Ternar.br b b₁ b₂, B.br_mem hb hb₁ hb₂, ?_⟩
    calc x
      _ = Ternar.br x b₁ (Ternar.br b₂ b₂ b₁) := by simp
      _ = Ternar.br (Ternar.br x b₁ b₂) b₂ (Ternar.br b₁ b b) := by
          rw [← Semiheap.br_assoc_right, Heap.br_self_right]
      _ = Ternar.br (Ternar.br x b₁ b₂) (Ternar.br b b₁ b₂) b :=
          (Semiheap.br_assoc_mid_right _ _ _ _ _).symm
  have hmem : Ternar.br (Ternar.br x b₁ b₂) x b₁ ∈ B := B.rel_br_mem hrel hb₁
  rwa [Semiheap.br_assoc_right] at hmem

end Normal

/-! ### Section 4: Quotient Heaps and Universal Property -/

/-- Quotient carrier `H ⧸ B` of a heap `H` by a nonempty sub-heap `B`. -/
def Quotient {H : Type*} [Heap H] (B : Subsemiheap H) (hB : (B : Set H).Nonempty) : Type _ :=
  _root_.Quotient (B.setoid hB)

section QuotientAPI

variable {H : Type*} [Heap H]

/-- Canonical projection `H → B.Quotient hB`. -/
def Quotient.mk (B : Subsemiheap H) (hB : (B : Set H).Nonempty) (a : H) : B.Quotient hB :=
  _root_.Quotient.mk (B.setoid hB) a

/-- Surjectivity of `Subsemiheap.Quotient.mk`. -/
theorem Quotient.mk_surjective (B : Subsemiheap H) (hB : (B : Set H).Nonempty) :
    Function.Surjective (Quotient.mk B hB) :=
  _root_.Quotient.mk_surjective

/-- Soundness for `Subsemiheap.Quotient.mk`: related elements have equal quotient classes. -/
theorem Quotient.sound {B : Subsemiheap H} {hB : (B : Set H).Nonempty} {a₁ a₂ : H}
    (h : B.rel a₁ a₂) : Quotient.mk B hB a₁ = Quotient.mk B hB a₂ := by
  exact _root_.Quotient.sound h

/-- Exactness for `Subsemiheap.Quotient.mk`: equal quotient classes come from `B.rel`. -/
theorem Quotient.exact {B : Subsemiheap H} {hB : (B : Set H).Nonempty} {a₁ a₂ : H}
    (h : Quotient.mk B hB a₁ = Quotient.mk B hB a₂) : B.rel a₁ a₂ := by
  exact _root_.Quotient.exact h

@[simp, grind =]
theorem Quotient.mk_eq_mk_iff {B : Subsemiheap H} {hB : (B : Set H).Nonempty} {a₁ a₂ : H} :
    Quotient.mk B hB a₁ = Quotient.mk B hB a₂ ↔ B.rel a₁ a₂ := by
  exact _root_.Quotient.eq

/-- Quotient induction principle for `Subsemiheap.Quotient`. -/
theorem Quotient.inductionOn {B : Subsemiheap H} {hB : (B : Set H).Nonempty}
    {motive : B.Quotient hB → Prop} (q : B.Quotient hB)
    (h : ∀ a : H, motive (Quotient.mk B hB a)) : motive q := by
  exact _root_.Quotient.inductionOn q h

/-- Two-variable quotient induction principle for `Subsemiheap.Quotient`. -/
theorem Quotient.inductionOn₂ {B : Subsemiheap H} {hB : (B : Set H).Nonempty}
    {motive : B.Quotient hB → B.Quotient hB → Prop} (q₁ q₂ : B.Quotient hB)
    (h : ∀ a₁ a₂ : H, motive (Quotient.mk B hB a₁) (Quotient.mk B hB a₂)) : motive q₁ q₂ := by
  exact _root_.Quotient.inductionOn₂ q₁ q₂ h

/-- Three-variable quotient induction principle for `Subsemiheap.Quotient`. -/
theorem Quotient.inductionOn₃ {B : Subsemiheap H} {hB : (B : Set H).Nonempty}
    {motive : B.Quotient hB → B.Quotient hB → B.Quotient hB → Prop}
    (q₁ q₂ q₃ : B.Quotient hB)
    (h : ∀ a₁ a₂ a₃ : H,
      motive (Quotient.mk B hB a₁) (Quotient.mk B hB a₂) (Quotient.mk B hB a₃)) :
    motive q₁ q₂ q₃ := by
  exact _root_.Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- `B.Quotient hB` is nonempty whenever `B` is nonempty. -/
instance Quotient.instNonempty (B : Subsemiheap H) (hB : (B : Set H).Nonempty) :
    Nonempty (B.Quotient hB) :=
  let ⟨b, _⟩ := hB; ⟨Quotient.mk B hB b⟩

/-- Underlying `Heap` structure on `B.Quotient hB` for a nonempty normal sub-heap `B`. -/
@[instance_reducible]
def Quotient.heap (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    Heap (B.Quotient hB) :=
  let instT : Ternar (B.Quotient hB) :=
    ⟨fun q₁ q₂ q₃ ↦
      _root_.Quotient.liftOn₂ q₁ q₂
        (fun a₁ a₂ ↦
          _root_.Quotient.liftOn q₃ (fun a₃ ↦ Quotient.mk B hB (Ternar.br a₁ a₂ a₃))
            (by intro _ _ h₃
                exact Quotient.sound
                  (IsNormal.br_rel B (B.rel_refl hB a₁) (B.rel_refl hB a₂) h₃)))
        (by intro _ _ _ _ h₁ h₂
            induction q₃ using Quotient.inductionOn with
            | h a₃ => exact Quotient.sound (IsNormal.br_rel B h₁ h₂ (B.rel_refl hB a₃)))⟩
  @Heap.ofAssocMalcev (B.Quotient hB) instT
    (by intro v w x y z
        induction v, w, x using Quotient.inductionOn₃ with | h a b c =>
        induction y, z using Quotient.inductionOn₂ with | h d e =>
        exact Quotient.sound (by rw [← Semiheap.br_assoc_right]; exact B.rel_refl hB _))
    (by intro x y
        induction x, y using Quotient.inductionOn₂ with | h a b =>
        exact Quotient.sound (by rw [Heap.br_self_left]; exact B.rel_refl hB _))
    (by intro x y
        induction x, y using Quotient.inductionOn₂ with | h a b =>
        exact Quotient.sound (by rw [Heap.br_self_right]; exact B.rel_refl hB _))

/-- Canonical `Heap` instance on `B.Quotient hB` for a nonempty normal sub-heap `B`. -/
instance Quotient.instHeap (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    Heap (B.Quotient hB) :=
  Quotient.heap B hB

/-- Underlying `Ternar` structure of `Subsemiheap.Quotient.instHeap`. -/
abbrev Quotient.instTernar (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    Ternar (B.Quotient hB) :=
  (Quotient.instHeap B hB).toTernar

@[simp, grind =]
theorem Quotient.mk_br (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal]
    (a₁ a₂ a₃ : H) :
    Quotient.mk B hB (Ternar.br a₁ a₂ a₃) =
      Ternar.br (Quotient.mk B hB a₁) (Quotient.mk B hB a₂) (Quotient.mk B hB a₃) := by rfl

/-- Bundled canonical quotient homomorphism `H → B.Quotient hB`. -/
def Quotient.mkHom (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    TernarHom H (B.Quotient hB) where
  toFun := Quotient.mk B hB
  map_br' := Quotient.mk_br B hB

@[simp, grind =]
theorem Quotient.mkHom_apply (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal]
    (a : H) : Quotient.mkHom B hB a = Quotient.mk B hB a := by rfl

/-- Coercion of `Subsemiheap.Quotient.mkHom` agrees with `Subsemiheap.Quotient.mk`. -/
theorem Quotient.coe_mkHom (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    ⇑(Quotient.mkHom B hB) = Quotient.mk B hB := by rfl

/-- Surjectivity of `Subsemiheap.Quotient.mkHom`. -/
theorem Quotient.mkHom_surjective (B : Subsemiheap H) (hB : (B : Set H).Nonempty) [B.IsNormal] :
    Function.Surjective (Quotient.mkHom B hB) := by
  exact Quotient.mk_surjective B hB

/-- Two `TernarHom`s out of `B.Quotient hB` agree iff their precompositions with
`Quotient.mkHom B hB` agree. -/
theorem Quotient.hom_ext {K : Type*} [Ternar K] {B : Subsemiheap H}
    {hB : (B : Set H).Nonempty} [B.IsNormal] {g₁ g₂ : TernarHom (B.Quotient hB) K}
    (h : g₁.comp (Quotient.mkHom B hB) = g₂.comp (Quotient.mkHom B hB)) : g₁ = g₂ :=
  TernarHom.ext fun q ↦ by
    induction q using Quotient.inductionOn with | h a => exact DFunLike.congr_fun h a

/-- The quotient of an abelian heap by any nonempty sub-heap is automatically an abelian heap. -/
instance Quotient.instIsAbelian [Semiheap.IsAbelian H] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) : Semiheap.IsAbelian (B.Quotient hB) :=
  Semiheap.IsAbelian.of_surjective (f := Quotient.mkHom B hB) (Quotient.mkHom_surjective B hB)

/-- A ternar homomorphism `f : TernarHom H K` into a heap `K` is constant on `B.rel` iff it maps
all of `B` to at most one point (`∀ b₁ ∈ B, ∀ b₂ ∈ B, f b₁ = f b₂`). -/
theorem Quotient.rel_imp_map_eq_iff {K : Type*} [Heap K] (B : Subsemiheap H)
    (f : TernarHom H K) :
    (∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂) ↔
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, f b₁ = f b₂ := by
  refine ⟨fun hf b₁ hb₁ b₂ hb₂ ↦ hf ⟨b₁, hb₁, B.br_mem hb₁ hb₂ hb₁⟩, fun hconst a₁ a₂ hrel ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := hrel
  have hfb : Ternar.br (f a₁) (f a₂) (f b) = f b := by
    rw [← f.map_br]; exact hconst _ hab _ hb
  calc f a₁
    _ = Ternar.br (f a₁) (f a₂) (Ternar.br (f b) (f b) (f a₂)) := by simp
    _ = Ternar.br (Ternar.br (f a₁) (f a₂) (f b)) (f b) (f a₂) :=
        (Semiheap.br_assoc_right _ _ _ _ _).symm
    _ = f a₂ := by rw [hfb, Heap.br_self_left]

/-- Universal property of `Subsemiheap.Quotient`: any `f : TernarHom H K` constant on `B.rel`
descends to a `TernarHom (B.Quotient hB) K`. -/
def Quotient.lift {K : Type*} [Ternar K] (B : Subsemiheap H) (hB : (B : Set H).Nonempty)
    [B.IsNormal] (f : TernarHom H K) (hf : ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂) :
    TernarHom (B.Quotient hB) K where
  toFun q := _root_.Quotient.liftOn q f fun _ _ h ↦ hf h
  map_br' q₁ q₂ q₃ := by
    induction q₁, q₂, q₃ using Quotient.inductionOn₃ with | h a₁ a₂ a₃ =>
    rw [← Quotient.mk_br]
    exact f.map_br a₁ a₂ a₃

@[simp, grind =]
theorem Quotient.lift_mk {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal] (f : TernarHom H K)
    (hf : ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂) (a : H) :
    Quotient.lift B hB f hf (Quotient.mk B hB a) = f a := by rfl

@[simp]
theorem Quotient.lift_comp_mkHom {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal] (f : TernarHom H K)
    (hf : ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂) :
    (Quotient.lift B hB f hf).comp (Quotient.mkHom B hB) = f := by
  ext x; rfl

/-- Uniqueness in the universal property of `Subsemiheap.Quotient.lift`. -/
theorem Quotient.lift_unique {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal] (f : TernarHom H K)
    (hf : ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂) (g : TernarHom (B.Quotient hB) K)
    (hg : g.comp (Quotient.mkHom B hB) = f) :
    g = Quotient.lift B hB f hf :=
  Quotient.hom_ext (hg.trans (Quotient.lift_comp_mkHom B hB f hf).symm)

/-- Equivalence formulation of the universal property of `Subsemiheap.Quotient`: homomorphisms
`B.Quotient hB → K` correspond bijectively to homomorphisms `f : TernarHom H K` constant on
`B.rel`. -/
def Quotient.liftEquiv {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal] :
    { f : TernarHom H K // ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂ } ≃
      TernarHom (B.Quotient hB) K where
  toFun p := Quotient.lift B hB p.val p.property
  invFun g := ⟨g.comp (Quotient.mkHom B hB), fun _ _ h ↦ congrArg g (Quotient.sound h)⟩
  left_inv p := Subtype.ext (Quotient.lift_comp_mkHom B hB p.val p.property)
  right_inv g := (Quotient.lift_unique B hB _ _ g rfl).symm

@[simp]
theorem Quotient.liftEquiv_apply {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal]
    (p : { f : TernarHom H K // ∀ ⦃a₁ a₂ : H⦄, B.rel a₁ a₂ → f a₁ = f a₂ }) :
    Quotient.liftEquiv B hB p = Quotient.lift B hB p.val p.property := by rfl

@[simp]
theorem Quotient.liftEquiv_symm_apply_coe {K : Type*} [Ternar K] (B : Subsemiheap H)
    (hB : (B : Set H).Nonempty) [B.IsNormal] (g : TernarHom (B.Quotient hB) K) :
    (Quotient.liftEquiv B hB |>.symm g).val = g.comp (Quotient.mkHom B hB) := by rfl

end QuotientAPI

/-! ### Section 5: Concrete Abelian and Non-Abelian Sub-Heap and Quotient Witnesses -/

section Witnesses

section IntWitness

attribute [local instance] Int.subAddHeap

private local instance instIsAbelianIntSubAdd : Semiheap.IsAbelian ℤ := Int.isAbelian_subAddHeap

/-- Sub-heap `2ℤ` of even integers inside `Int.subAddHeap`. -/
def intEvenSubheap : Subsemiheap ℤ where
  carrier := {n : ℤ | n % 2 = 0}
  br_mem' {a b c} ha hb hc := by
    change (a - b + c) % 2 = 0
    simp only [Set.mem_ofPred_eq] at ha hb hc
    omega

/-- `Subsemiheap.intEvenSubheap` is nonempty (`0 ∈ 2ℤ`). -/
theorem intEvenSubheap_nonempty : (intEvenSubheap : Set ℤ).Nonempty :=
  ⟨0, by change (0 : ℤ) % 2 = 0; rfl⟩

/-- `intEvenSubheap.rel a₁ a₂` holds iff `a₁` and `a₂` have the same parity modulo `2`. -/
theorem intEvenSubheap_rel_iff (a₁ a₂ : ℤ) :
    intEvenSubheap.rel a₁ a₂ ↔ a₁ % 2 = a₂ % 2 := by
  rw [intEvenSubheap.rel_iff_forall intEvenSubheap_nonempty]
  refine ⟨fun h ↦ ?_, fun h b hb ↦ ?_⟩
  · have h0 : (a₁ - a₂ + 0) % 2 = 0 := h 0 (by change (0 : ℤ) % 2 = 0; rfl)
    omega
  · change (a₁ - a₂ + b) % 2 = 0
    change b % 2 = 0 at hb
    omega

/-- The quotient of `Int.subAddHeap` by `2ℤ` is a nontrivial abelian heap (`[0] ≠ [1]`). -/
theorem intEvenSubheap_quotient_nontrivial :
    Nontrivial (intEvenSubheap.Quotient intEvenSubheap_nonempty) :=
  ⟨Quotient.mk intEvenSubheap intEvenSubheap_nonempty 0,
   Quotient.mk intEvenSubheap intEvenSubheap_nonempty 1,
   fun h ↦ by
     have hrel := (intEvenSubheap_rel_iff 0 1).mp (Quotient.exact h)
     omega⟩

end IntWitness

section DihedralWitness

attribute [local instance] Int.dihedralHeap

/-- Translation sub-heap `ℤ × {false}` of the non-abelian dihedral heap `Int.dihedralHeap`. -/
def dihedralTransSubheap : Subsemiheap (ℤ × Bool) where
  carrier := {p : ℤ × Bool | p.2 = false}
  br_mem' {a b c} ha hb hc := by
    simp only [Set.mem_ofPred_eq] at ha hb hc
    change xor (xor a.2 b.2) c.2 = false
    rw [ha, hb, hc]; rfl

/-- `Subsemiheap.dihedralTransSubheap` is nonempty (`(0, false) ∈ ℤ × {false}`). -/
theorem dihedralTransSubheap_nonempty : (dihedralTransSubheap : Set (ℤ × Bool)).Nonempty :=
  ⟨(0, false), by change (false : Bool) = false; rfl⟩

/-- `Subsemiheap.dihedralTransSubheap` is a normal sub-heap of the non-abelian heap
`Int.dihedralHeap`. -/
theorem isNormal_dihedralTransSubheap : dihedralTransSubheap.IsNormal where
  conj_mem := by
    rintro ⟨x, sx⟩ ⟨b₁, sb₁⟩ ⟨b₂, sb₂⟩ hb₁ hb₂
    change sb₁ = false at hb₁; change sb₂ = false at hb₂
    subst hb₁; subst hb₂; cases sx <;> rfl

private local instance instIsNormalDihedralTrans : dihedralTransSubheap.IsNormal :=
  isNormal_dihedralTransSubheap

/-- The quotient of the non-abelian dihedral heap by `dihedralTransSubheap` has two distinct
cosets (`[(0, false)] ≠ [(0, true)]`). -/
theorem dihedralTransSubheap_quotient_nontrivial :
    Nontrivial (dihedralTransSubheap.Quotient dihedralTransSubheap_nonempty) :=
  ⟨Quotient.mk dihedralTransSubheap dihedralTransSubheap_nonempty (0, false),
   Quotient.mk dihedralTransSubheap dihedralTransSubheap_nonempty (0, true),
   fun h ↦ by
     obtain ⟨⟨b, sb⟩, hb, hbr⟩ := Quotient.exact h
     change sb = false at hb; subst hb; cases hbr⟩

/-- Two-element reflection sub-heap `{0} × Bool` of `Int.dihedralHeap`. -/
def dihedralReflSubheap : Subsemiheap (ℤ × Bool) where
  carrier := {p : ℤ × Bool | p.1 = 0}
  br_mem' := by
    rintro ⟨a, sa⟩ ⟨b, sb⟩ ⟨c, sc⟩ ha hb hc
    simp only [Set.mem_ofPred_eq] at ha hb hc
    subst ha; subst hb; subst hc
    change (0 : ℤ) + cond (xor sa sb) (0 - 0) (0 - 0) = 0
    cases sa <;> cases sb <;> rfl

/-- `Subsemiheap.dihedralReflSubheap` is nonempty (`(0, false) ∈ {0} × Bool`). -/
theorem dihedralReflSubheap_nonempty : (dihedralReflSubheap : Set (ℤ × Bool)).Nonempty :=
  ⟨(0, false), by change (0 : ℤ) = 0; rfl⟩

/-- `Subsemiheap.dihedralReflSubheap` is *not* normal in `Int.dihedralHeap`. -/
theorem not_isNormal_dihedralReflSubheap : ¬ dihedralReflSubheap.IsNormal := by
  intro hN
  have hmem := @IsNormal.conj_mem (ℤ × Bool) Int.dihedralHeap dihedralReflSubheap hN
    (1, false) (0, false) (0, true) (by change (0 : ℤ) = 0; rfl) (by change (0 : ℤ) = 0; rfl)
  change ((1 : ℤ) + cond (xor false false)
    (0 - (0 + cond (xor true false) (1 - 0) (0 - 1)))
    ((0 + cond (xor true false) (1 - 0) (0 - 1)) - 0)) = 0 at hmem
  simp at hmem

/-- Witness of a nonempty sub-heap of a heap that fails `Subsemiheap.IsNormal`. -/
theorem exists_not_isNormal :
    ∃ (H : Type) (h : Heap H) (B : @Subsemiheap H h.toTernar),
      (B : Set H).Nonempty ∧ ¬ @IsNormal H h B :=
  ⟨ℤ × Bool, Int.dihedralHeap, dihedralReflSubheap, dihedralReflSubheap_nonempty,
   not_isNormal_dihedralReflSubheap⟩

end DihedralWitness

end Witnesses

end Subsemiheap
