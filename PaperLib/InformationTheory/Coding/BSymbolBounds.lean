module

public import PaperLib.InformationTheory.Coding.BSymbol
public import PaperLib.InformationTheory.Coding.JohnsonElias
public import PaperLib.InformationTheory.Coding.ProjectiveHamming

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# $b$-Symbol Extension Embeddings, Recurrence, Code-Size Bounds, and Linear Programming Bound

Structural embeddings, cyclic-splitting inequalities, and combinatorial/LP bounds for $b$-symbol
read channels on `Fin n → α`:
1. **Extension embedding**: `TauCeti.bSymbolExtensionEmbed`, `TauCeti.exists_bSymbolFieldExtension`,
   `TauCeti.maxBSymbolCodeCard_le_maxHammingCodeCard_pow`,
   `TauCeti.exists_hammingCode_image_of_field`, `TauCeti.card_le_maxHammingCodeCard_pow_of_field`.
2. **Four-block & recurrence**: `TauCeti.bSymbolCrossWindowWeight`,
   `TauCeti.bSymbol_fourBlock_ineq`, `TauCeti.bSymbolWeight_append_le`,
   `TauCeti.maxBSymbolCodeCard_recurrence_mul_le`.
3. **Code-size bounds**: `TauCeti.maxBSymbolCodeCard_even_johnson_le`,
   `TauCeti.maxBSymbolConstWeightCodeCard_cast_le_restrictedJohnson`,
   `TauCeti.maxBSymbolCodeCard_plotkin_le`, `TauCeti.maxBSymbolCodeCard_spherePacking_le`,
   `TauCeti.maxBSymbolCodeCard_elias_le`, `TauCeti.pow_le_maxBSymbolCodeCard_mul_bSymbolBallVolume`.
4. **Simplex concatenation & LP**: `TauCeti.bSymbolSimplexConcat`,
   `TauCeti.bSymbolWeightPolynomial`, `TauCeti.weightPolynomial_image_bSymbolSimplexConcat`,
   `TauCeti.IsBSymbolLPFeasible`, `TauCeti.bSymbolLPBound`,
   `TauCeti.maxBSymbolCodeCard_le_bSymbolLPBound`, `TauCeti.IsBSymbolLPTruncatedFeasible`,
   `TauCeti.maxBSymbolCodeCard_le_bSymbolLPTruncatedBound`.
5. **Concrete `[Nontrivial]` witnesses**: sharp evaluations and separation counterexamples.

## References

* Gyanendra K. Verma, Nupur Patanker, Abhay Kumar Singh, *Code size constraints in b-symbol read
  channels: A bound analysis*, arXiv:2504.10088 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open Finset

/-! ### 1. Finite-Field Extension Embedding -/

section ExtensionEmbedding

/-- $F$-linear map sending `x : Fin n → F` to
`i ↦ ∑ j : Fin b, (bSymbolRead b n x i j) • γ ^ j.val`. -/
def bSymbolExtensionEmbed {F E : Type*} [Field F] [Ring E] [Algebra F E]
    (b n : ℕ) (γ : E) : (Fin n → F) →ₗ[F] (Fin n → E) where
  toFun x i := ∑ j : Fin b, (bSymbolRead b n x i j) • γ ^ j.val
  map_add' x y := by ext i; simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [smul_eq_mul, mul_smul, Finset.smul_sum]
/-- Definitional expansion of `TauCeti.bSymbolExtensionEmbed`. -/
theorem bSymbolExtensionEmbed_def {F E : Type*} [Field F] [Ring E] [Algebra F E]
    (b n : ℕ) (γ : E) (x : Fin n → F) :
    bSymbolExtensionEmbed b n γ x = fun i ↦ ∑ j : Fin b, bSymbolRead b n x i j • γ ^ j.val := rfl
/-- Coordinate evaluation of `TauCeti.bSymbolExtensionEmbed`. -/
@[simp, grind =]
theorem bSymbolExtensionEmbed_apply {F E : Type*} [Field F] [Ring E] [Algebra F E]
    (b n : ℕ) (γ : E) (x : Fin n → F) (i : Fin n) :
    bSymbolExtensionEmbed b n γ x i = ∑ j : Fin b, (bSymbolRead b n x i j) • γ ^ j.val := rfl
/-- Isometric weight preservation of `bSymbolExtensionEmbed` under $F$-linear independence. -/
theorem hammingNorm_bSymbolExtensionEmbed {F E : Type*} [Field F] [Ring E] [Algebra F E]
    [DecidableEq F] [DecidableEq E] {b n : ℕ} {γ : E}
    (hγ : LinearIndependent F (fun j : Fin b ↦ γ ^ j.val)) (x : Fin n → F) :
    hammingNorm (bSymbolExtensionEmbed b n γ x) = bSymbolWeight b x := by
  rw [bSymbolWeight_def, hammingNorm, hammingNorm]; congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ne_eq, bSymbolExtensionEmbed_apply]
  have hiff : (∑ j : Fin b, (bSymbolRead b n x i j) • γ ^ j.val = 0) ↔
      bSymbolRead b n x i = 0 :=
    ⟨fun h ↦ funext fun j ↦ Fintype.linearIndependent_iff.mp hγ (bSymbolRead b n x i) h j,
      fun h ↦ by rw [h]; simp⟩
  exact not_congr hiff
/-- Isometric distance preservation of `bSymbolExtensionEmbed` under $F$-linear independence. -/
theorem hammingDist_bSymbolExtensionEmbed {F E : Type*} [Field F] [Ring E] [Algebra F E]
    [DecidableEq F] [DecidableEq E] {b n : ℕ} {γ : E}
    (hγ : LinearIndependent F (fun j : Fin b ↦ γ ^ j.val)) (x y : Fin n → F) :
    hammingDist (bSymbolExtensionEmbed b n γ x) (bSymbolExtensionEmbed b n γ y) =
      bSymbolDist b x y := by
  rw [hammingDist_eq_hammingNorm_sub, ← map_sub, hammingNorm_bSymbolExtensionEmbed hγ,
    bSymbolDist_eq_bSymbolWeight_sub]
/-- Injectivity of `bSymbolExtensionEmbed` when `1 ≤ b` and powers of `γ` are independent. -/
theorem bSymbolExtensionEmbed_injective {F E : Type*} [Field F] [Ring E] [Algebra F E]
    {b : ℕ} (hb : 1 ≤ b) (n : ℕ) {γ : E}
    (hγ : LinearIndependent F (fun j : Fin b ↦ γ ^ j.val)) :
    Function.Injective (bSymbolExtensionEmbed (F := F) b n γ) := by
  classical
  intro x y hxy; exact (bSymbolDist_eq_zero_iff hb).mp
    (by rw [← hammingDist_bSymbolExtensionEmbed hγ, hxy, hammingDist_self])
/-- **Degree-`b` finite-field primitive-element extension** over any finite field `F` (`1 ≤ b`). -/
theorem exists_bSymbolFieldExtension (F : Type*) [Field F] [Fintype F] {b : ℕ} (hb : 1 ≤ b) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Fintype E) (γ : E) (f : Polynomial F),
      f.Monic ∧ Irreducible f ∧ f.natDegree = b ∧ Polynomial.aeval γ f = 0 ∧
        Algebra.adjoin F ({γ} : Set E) = ⊤ ∧ Fintype.card E = Fintype.card F ^ b ∧
        Module.finrank F E = b ∧ LinearIndependent F (fun j : Fin b ↦ γ ^ j.val) := by
  obtain ⟨p, _⟩ := CharP.exists F; have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero b := ⟨by omega⟩; let E := FiniteField.Extension F p b
  have : Fintype E := Fintype.ofFinite E; let pb := Field.powerBasisOfFiniteOfSeparable F E
  have hfin : Module.finrank F E = b := FiniteField.finrank_extension F p b
  have hdeg : (minpoly F pb.gen).natDegree = b := by rw [pb.natDegree_minpoly, ← pb.finrank, hfin]
  refine ⟨E, inferInstance, inferInstance, inferInstance, pb.gen, minpoly F pb.gen,
    minpoly.monic pb.isIntegral_gen, minpoly.irreducible pb.isIntegral_gen, hdeg,
    minpoly.aeval F pb.gen, pb.adjoin_gen_eq_top, by
      rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card],
    hfin, (linearIndependent_pow (K := F) pb.gen).comp (finCongr hdeg.symm)
      (finCongr hdeg.symm).injective⟩
/-- **Hamming-extension upper bound on $b$-symbol code size** (`1 ≤ b`, `1 ≤ q`). -/
theorem maxBSymbolCodeCard_le_maxHammingCodeCard_pow {b q : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (n d : ℕ) : maxBSymbolCodeCard b q n d ≤ maxHammingCodeCard (q ^ b) n d := by
  obtain ⟨C, -, hdist, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n d
  rw [← hcard, ← Finset.card_image_of_injective C (bSymbolRead_injective hb n (Fin q))]
  exact card_le_maxHammingCodeCard (q := q ^ b) (n := n) (d := d) (fun u hu v hv huv ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rw [← bSymbolDist_def]; exact hdist x hx y hy (fun h ↦ huv (congrArg _ h)))
    (Fintype.card_fin n) (by simp [Fintype.card_fin])
/-- **Hamming-extension upper bound on constant-$b$-symbol-weight code size**. -/
theorem maxBSymbolConstWeightCodeCard_le_maxHammingConstWeightCodeCard_pow {b q : ℕ}
    (hb : 1 ≤ b) (hq : 1 ≤ q) (n d w : ℕ) :
    maxBSymbolConstWeightCodeCard b q n d w ≤ maxHammingConstWeightCodeCard (q ^ b) n d w := by
  classical
  have : NeZero q := ⟨by omega⟩
  by_cases hsph : 0 < bSymbolSphereVolume b q n w
  · obtain ⟨C, -, hwt, hdist, hcard⟩ := exists_bSymbolConstWeightCode_card_eq b q n d w hsph
    rw [← hcard, ← Finset.card_image_of_injective C (bSymbolRead_injective hb n (Fin q))]
    exact card_le_maxHammingConstWeightCodeCard (q := q ^ b) (n := n) (d := d) (w := w)
      (fun u hu ↦ by
        rcases Finset.mem_image.mp hu with ⟨c, hc, rfl⟩; rw [← bSymbolWeight_def]; exact hwt c hc)
      (fun u hu v hv huv ↦ by
        rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
        rw [← bSymbolDist_def]; exact hdist x hx y hy (fun h ↦ huv (congrArg _ h)))
      (Fintype.card_fin n) (by simp [Fintype.card_fin])
  · rw [maxBSymbolConstWeightCodeCard_def]; refine (Finset.sup_eq_zero.mpr fun C hC ↦ ?_).trans_le
      (Nat.zero_le _)
    obtain ⟨⟨c, hc⟩, hwt, -⟩ := (Finset.mem_filter.mp hC).2
    have hpos : 0 < (bSymbolSphere b (0 : Fin n → Fin q) w).card :=
      Finset.card_pos.mpr ⟨c, by rw [mem_bSymbolSphere, bSymbolDist_zero_left]; exact hwt c hc⟩
    rw [← bSymbolSphereVolume_eq_card] at hpos; exact absurd hpos hsph
/-- **Field-extension isometric code image** into a degree-`b` extension `E / F`. -/
theorem exists_hammingCode_image_of_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : ℕ} (hb : 1 ≤ b) {n : ℕ} (C : Finset (Fin n → F)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : Fintype E) (_ : DecidableEq E)
      (γ : E), Fintype.card E = Fintype.card F ^ b ∧
      let C' : Finset (Fin n → E) := C.image (bSymbolExtensionEmbed b n γ)
      C'.card = C.card ∧
        (∀ c ∈ C, hammingNorm (bSymbolExtensionEmbed b n γ c) = bSymbolWeight b c) ∧
        (∀ x ∈ C, ∀ y ∈ C, hammingDist (bSymbolExtensionEmbed b n γ x)
          (bSymbolExtensionEmbed b n γ y) = bSymbolDist b x y) ∧
        Set.hammingMinDist (C' : Set (Fin n → E)) = bSymbolMinDist b (C : Set (Fin n → F)) := by
  classical
  obtain ⟨E, hF, hAlg, hFin, γ, _, -, -, -, -, -, hcardE, -, hli⟩ :=
    exists_bSymbolFieldExtension F hb
  have hinj := bSymbolExtensionEmbed_injective (F := F) hb n hli
  refine ⟨E, hF, hAlg, hFin, inferInstance, γ, hcardE, Finset.card_image_of_injective C hinj,
    fun c _ ↦ hammingNorm_bSymbolExtensionEmbed hli c,
    fun x _ y _ ↦ hammingDist_bSymbolExtensionEmbed hli x y, ?_⟩
  rw [bSymbolMinDist_def, Set.hammingMinDist_def]; congr 1; ext m; constructor
  · rintro ⟨_, hx', _, hy', hxy', rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx') with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy') with ⟨y, hy, rfl⟩
    exact ⟨x, hx, y, hy, fun h ↦ hxy' (congrArg _ h),
      (hammingDist_bSymbolExtensionEmbed hli x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨_, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy,
      hinj.ne hxy, hammingDist_bSymbolExtensionEmbed hli x y⟩
/-- **Field-extension code-size bound**: `C.card ≤ maxHammingCodeCard (|F|^b) n d`. -/
theorem card_le_maxHammingCodeCard_pow_of_field {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n d : ℕ} (hb : 1 ≤ b) {C : Finset (Fin n → F)}
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    C.card ≤ maxHammingCodeCard (Fintype.card F ^ b) n d := by
  obtain ⟨E, _, _, _, _, γ, hcardE, hcardC', -, hdist_eq, -⟩ :=
    exists_hammingCode_image_of_field hb C
  rw [← hcardC']; exact card_le_maxHammingCodeCard (fun u hu v hv huv ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rw [hdist_eq x hx y hy]; exact hdist x hx y hy (fun h ↦ huv (congrArg _ h)))
    (Fintype.card_fin n) hcardE
end ExtensionEmbedding

/-! ### 2. Four-Block Sliding-Window Inequality and $b$-Symbol Recurrence Bound -/
section RecurrenceBound
/-- Cross-boundary $b$-symbol window weight of `(b - 1)`-blocks `u, v : Fin (b - 1) → α`. -/
def bSymbolCrossWindowWeight {α : Type*} [Zero α] [DecidableEq α] {b : ℕ}
    (u v : Fin (b - 1) → α) : ℕ :=
  (Finset.univ.filter fun t : Fin (b - 1) ↦
    (∃ i : Fin (b - 1), t.val ≤ i.val ∧ u i ≠ 0) ∨
    (∃ j : Fin (b - 1), j.val ≤ t.val ∧ v j ≠ 0)).card
/-- Definitional expansion of `TauCeti.bSymbolCrossWindowWeight`. -/
theorem bSymbolCrossWindowWeight_def {α : Type*} [Zero α] [DecidableEq α] {b : ℕ}
    (u v : Fin (b - 1) → α) :
    bSymbolCrossWindowWeight u v = (Finset.univ.filter fun t : Fin (b - 1) ↦
      (∃ i : Fin (b - 1), t.val ≤ i.val ∧ u i ≠ 0) ∨
      (∃ j : Fin (b - 1), j.val ≤ t.val ∧ v j ≠ 0)).card := rfl
@[simp]
theorem bSymbolCrossWindowWeight_zero_zero {α : Type*} [Zero α] [DecidableEq α] (b : ℕ) :
    bSymbolCrossWindowWeight (0 : Fin (b - 1) → α) 0 = 0 := by simp [bSymbolCrossWindowWeight_def]
private lemma card_filter_lt_val {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun s : Fin k ↦ s.val < m).card = m := by
  have h : (Finset.univ.filter fun s : Fin k ↦ s.val < m).card =
      (Finset.univ : Finset (Fin m)).card :=
    Finset.card_bij (fun s hs ↦ ⟨s.val, (Finset.mem_filter.mp hs).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := m)) h))
      (fun t _ ↦ ⟨⟨t.val, t.isLt.trans_le hm⟩, by simp [t.isLt], rfl⟩)
  simpa using h
private lemma card_filter_le_val {k m : ℕ} (hm : m ≤ k) :
    (Finset.univ.filter fun s : Fin k ↦ m ≤ s.val).card = k - m := by
  have h : (Finset.univ.filter fun s : Fin k ↦ m ≤ s.val).card =
      (Finset.univ : Finset (Fin (k - m))).card :=
    Finset.card_bij (fun s hs ↦ ⟨s.val - m, by
        have := (Finset.mem_filter.mp hs).2; have := s.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun s₁ hs₁ s₂ hs₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hs₁).2; have := (Finset.mem_filter.mp hs₂).2
        have hv := congrArg (Fin.val (n := k - m)) h; dsimp only at hv; omega))
      (fun t _ ↦ ⟨⟨m + t.val, by have := t.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right m t.val⟩, Fin.ext (by simp)⟩)
  simpa using h
/-- **Closed formula for cross-window weight**:
`bSymbolCrossWindowWeight u v =
  min (b - 1) (bSymbolCrossWindowWeight u 0 + bSymbolCrossWindowWeight 0 v)`. -/
theorem bSymbolCrossWindowWeight_eq_min {α : Type*} [Zero α] [DecidableEq α] {b : ℕ}
    (u v : Fin (b - 1) → α) : bSymbolCrossWindowWeight u v =
      min (b - 1) (bSymbolCrossWindowWeight u 0 + bSymbolCrossWindowWeight 0 v) := by
  let L := Finset.univ.filter fun t : Fin (b - 1) ↦ ∃ i : Fin (b - 1), t.val ≤ i.val ∧ u i ≠ 0
  let R := Finset.univ.filter fun t : Fin (b - 1) ↦ ∃ j : Fin (b - 1), j.val ≤ t.val ∧ v j ≠ 0
  have hLm (t : Fin (b - 1)) : t ∈ L ↔ t.val < L.card := ⟨fun ht ↦ by
    obtain ⟨i, hti, hui⟩ := (Finset.mem_filter.mp ht).2
    have h := (card_filter_lt_val (by omega : t.val + 1 ≤ b - 1)).symm.trans_le
      (Finset.card_le_card (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i,
        by have := (Finset.mem_filter.mp hs).2; omega, hui⟩ :
        (Finset.univ.filter fun s : Fin (b - 1) ↦ s.val < t.val + 1) ⊆ L))
    change t.val + 1 ≤ L.card at h; omega, fun hlt ↦ by_contra fun ht ↦ by
    have h := (Finset.card_le_card (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      by_contra hge; obtain ⟨i, hsi, hui⟩ := (Finset.mem_filter.mp hs).2
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by omega, hui⟩)⟩ :
      L ⊆ Finset.univ.filter fun s : Fin (b - 1) ↦ s.val < t.val)).trans_eq
      (card_filter_lt_val t.isLt.le)
    change L.card ≤ t.val at h; omega⟩
  have hR_le : R.card ≤ b - 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hRm (t : Fin (b - 1)) : t ∈ R ↔ (b - 1) - R.card ≤ t.val := ⟨fun ht ↦ by
    obtain ⟨j, hjt, hvj⟩ := (Finset.mem_filter.mp ht).2
    have h := (card_filter_le_val t.isLt.le).symm.trans_le (Finset.card_le_card (fun s hs ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j,
        by have := (Finset.mem_filter.mp hs).2; omega, hvj⟩ :
      (Finset.univ.filter fun s : Fin (b - 1) ↦ t.val ≤ s.val) ⊆ R))
    change (b - 1) - t.val ≤ R.card at h; omega, fun hge ↦ by_contra fun ht ↦ by
    have h := (Finset.card_le_card (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      by_contra hlt; obtain ⟨j, hjs, hvj⟩ := (Finset.mem_filter.mp hs).2
      exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, by omega, hvj⟩)⟩ :
      R ⊆ Finset.univ.filter fun s : Fin (b - 1) ↦ t.val + 1 ≤ s.val)).trans_eq
      (card_filter_le_val (by omega : t.val + 1 ≤ b - 1))
    change R.card ≤ (b - 1) - (t.val + 1) at h; omega⟩
  rw [show bSymbolCrossWindowWeight u v = (L ∪ R).card by
      rw [bSymbolCrossWindowWeight_def]; congr 1; ext t; simp [L, R],
    show bSymbolCrossWindowWeight u 0 = L.card by simp [bSymbolCrossWindowWeight_def, L],
    show bSymbolCrossWindowWeight 0 v = R.card by simp [bSymbolCrossWindowWeight_def, R]]
  by_cases hsum : b - 1 ≤ L.card + R.card
  · rw [Finset.eq_univ_iff_forall.mpr (fun t ↦ Finset.mem_union.mpr (if h : t.val < L.card
      then Or.inl ((hLm t).mpr h) else Or.inr ((hRm t).mpr (by omega)))),
      Finset.card_univ, Fintype.card_fin]; omega
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      have := (hLm t).mp h1; have := (hRm t).mp h2; omega)]; omega
/-- **Four-block sliding-window inequality**. -/
theorem bSymbol_fourBlock_ineq {α : Type*} [Zero α] [DecidableEq α] {b : ℕ}
    (uL uR vL vR : Fin (b - 1) → α) :
    bSymbolCrossWindowWeight uL uR + bSymbolCrossWindowWeight vL vR ≤
      bSymbolCrossWindowWeight uL vR + bSymbolCrossWindowWeight vL uR + (b - 1) := by
  rw [bSymbolCrossWindowWeight_eq_min uL uR, bSymbolCrossWindowWeight_eq_min vL vR,
    bSymbolCrossWindowWeight_eq_min uL vR, bSymbolCrossWindowWeight_eq_min vL uR]; omega
/-- **Three-block zero-prefix inequality**. -/
theorem bSymbol_threeBlock_ineq {α : Type*} [Zero α] [DecidableEq α] {b : ℕ}
    (uR vL : Fin (b - 1) → α) :
    bSymbolCrossWindowWeight 0 uR + bSymbolCrossWindowWeight vL 0 ≤
      bSymbolCrossWindowWeight vL uR + (b - 1) := by
  have h := bSymbol_fourBlock_ineq (0 : Fin (b - 1) → α) uR vL 0
  rw [bSymbolCrossWindowWeight_zero_zero, zero_add] at h; exact h
private lemma fin_append_mod {α : Type*} {l m : ℕ} (u : Fin l → α) (v : Fin m → α) {k : ℕ}
    (hk : k < l + m) : Fin.append u v ⟨k % (l + m), Nat.mod_lt _ (by omega)⟩ =
      if h : k < l then u ⟨k, h⟩ else v ⟨k - l, by omega⟩ := by
  rw [show (⟨k % (l + m), Nat.mod_lt _ (by omega)⟩ : Fin (l + m)) = ⟨k, hk⟩ from
    Fin.ext (Nat.mod_eq_of_lt hk)]; split_ifs with h
  · rw [show (⟨k, hk⟩ : Fin (l + m)) = Fin.castAdd m ⟨k, h⟩ from Fin.ext rfl, Fin.append_left]
  · rw [show (⟨k, hk⟩ : Fin (l + m)) = Fin.natAdd l ⟨k - l, by omega⟩ from
      Fin.ext (by simp; omega), Fin.append_right]
private def leftCrossBlock {α : Type*} (b : ℕ) {m : ℕ} (hbm : b - 1 ≤ m) (v : Fin m → α) :
    Fin (b - 1) → α := fun t ↦ v ⟨t.val, t.isLt.trans_le hbm⟩
private def rightCrossBlock {α : Type*} (b : ℕ) {l : ℕ} (hbl : b - 1 ≤ l) (u : Fin l → α) :
    Fin (b - 1) → α := fun t ↦ u ⟨l - (b - 1) + t.val, by have := t.isLt; omega⟩
private def interiorWindowWeight (b : ℕ) {l : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (u : Fin l → α) : ℕ :=
  (Finset.univ.filter fun i : Fin l ↦ i.val < l - (b - 1) ∧ bSymbolRead b l u i ≠ 0).card
private lemma bSymbolWeight_eq_sum_ind {α : Type*} [Zero α] [DecidableEq α] {b n : ℕ}
    (x : Fin n → α) :
    bSymbolWeight b x = ∑ i : Fin n, if bSymbolRead b n x i ≠ 0 then 1 else 0 := by
  rw [bSymbolWeight_def, hammingNorm, Finset.card_filter]
private lemma bSymbolRead_append_castAdd_interior {α : Type*} {b l m : ℕ} (u : Fin l → α)
    (v : Fin m → α) {i : Fin l} (hi : i.val < l - (b - 1)) :
    bSymbolRead b (l + m) (Fin.append u v) (Fin.castAdd m i) = bSymbolRead b l u i := by
  have := i.isLt; have : NeZero l := ⟨by omega⟩; have : NeZero (l + m) := ⟨by omega⟩
  ext s; rw [bSymbolRead_apply_val, bSymbolRead_apply_val, Fin.val_castAdd]
  have hlt : i.val + s.val < l := by have := s.isLt; omega
  rw [fin_append_mod u v (by omega)]; split_ifs
  congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hlt])
private lemma cross_window_iff_append_castAdd {α : Type*} [Zero α] {b l m : ℕ} (hb : 2 ≤ b)
    (hbl : b ≤ l) (hbm : b ≤ m) (u : Fin l → α) (v : Fin m → α) (t : Fin (b - 1)) :
    bSymbolRead b (l + m) (Fin.append u v)
        (Fin.castAdd m ⟨l - (b - 1) + t.val, by have := t.isLt; omega⟩) ≠ 0 ↔
      (∃ i : Fin (b - 1), t.val ≤ i.val ∧ rightCrossBlock b (by omega) u i ≠ 0) ∨
      (∃ j : Fin (b - 1), j.val ≤ t.val ∧ leftCrossBlock b (by omega) v j ≠ 0) := by
  have : NeZero (l + m) := ⟨by omega⟩; constructor
  · intro hne; obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    rw [bSymbolRead_apply_val, Fin.val_castAdd] at hs; dsimp only at hs
    have := t.isLt; have := s.isLt; rw [fin_append_mod u v (by omega)] at hs; split_ifs at hs
    · exact Or.inl ⟨⟨t.val + s.val, by omega⟩, by dsimp; omega,
        by simpa [rightCrossBlock, Nat.add_assoc] using hs⟩
    · exact Or.inr ⟨⟨l - (b - 1) + t.val + s.val - l, by omega⟩,
        by dsimp; omega, by simpa [leftCrossBlock] using hs⟩
  · rintro (⟨r, htr, hr⟩ | ⟨r, hrt, hr⟩) hz
    · have hs0 := congrFun hz ⟨r.val - t.val, by have := r.isLt; omega⟩
      rw [bSymbolRead_apply_val, Fin.val_castAdd] at hs0; dsimp only at hs0
      rw [fin_append_mod u v (by have := r.isLt; omega)] at hs0; split_ifs at hs0 with h
      · exact hr (by simpa [rightCrossBlock,
          show l - (b - 1) + t.val + (r.val - t.val) = l - (b - 1) + r.val by omega] using hs0)
      · exfalso; have := r.isLt; omega
    · have := t.isLt; have hs0 := congrFun hz ⟨(b - 1) - t.val + r.val, by omega⟩
      rw [bSymbolRead_apply_val, Fin.val_castAdd] at hs0; dsimp only at hs0
      rw [fin_append_mod u v (by have := r.isLt; omega)] at hs0; split_ifs at hs0 with h
      · exfalso; omega
      · exact hr (by simpa [leftCrossBlock,
          show l - (b - 1) + t.val + ((b - 1) - t.val + r.val) - l = r.val by omega] using hs0)
private lemma card_filter_castAdd_append {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ}
    (hb : 2 ≤ b) (hbl : b ≤ l) (hbm : b ≤ m) (u : Fin l → α) (v : Fin m → α) :
    (Finset.univ.filter fun i : Fin l ↦
      bSymbolRead b (l + m) (Fin.append u v) (Fin.castAdd m i) ≠ 0).card =
      interiorWindowWeight b u + bSymbolCrossWindowWeight (rightCrossBlock b (by omega) u)
        (leftCrossBlock b (by omega) v) := by
  let S := Finset.univ.filter fun i : Fin l ↦
    bSymbolRead b (l + m) (Fin.append u v) (Fin.castAdd m i) ≠ 0
  have hS : S = S.filter (fun i : Fin l ↦ i.val < l - (b - 1)) ∪
      S.filter (fun i : Fin l ↦ l - (b - 1) ≤ i.val) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun h ↦ if hi : i.val < l - (b - 1) then Or.inl ⟨h, hi⟩ else Or.inr ⟨h, by omega⟩,
      by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hA : (S.filter fun i : Fin l ↦ i.val < l - (b - 1)).card = interiorWindowWeight b u := by
    rw [interiorWindowWeight]; congr 1; ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    exact and_congr_right fun hi ↦ by rw [bSymbolRead_append_castAdd_interior u v hi]
  have hB : (S.filter fun i : Fin l ↦ l - (b - 1) ≤ i.val).card = bSymbolCrossWindowWeight
      (rightCrossBlock b (by omega) u) (leftCrossBlock b (by omega) v) := by
    rw [bSymbolCrossWindowWeight_def]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val - (l - (b - 1)), by
        have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hi).2
        have hc := (cross_window_iff_append_castAdd hb hbl hbm u v
          ⟨i.val - (l - (b - 1)), by have := i.isLt; omega⟩).mp
        rw [show (⟨l - (b - 1) + (i.val - (l - (b - 1))), by have := i.isLt; omega⟩ : Fin l) = i
          from Fin.ext (by dsimp; omega)] at hc
        exact hc (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg (Fin.val (n := b - 1)) h; dsimp only at hv; omega))
      (fun t ht ↦ ⟨⟨l - (b - 1) + t.val, by have := t.isLt; omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (cross_window_iff_append_castAdd hb hbl hbm
          u v t).mpr (Finset.mem_filter.mp ht).2⟩, by dsimp; omega⟩, Fin.ext (by simp)⟩)
  change S.card = _; rw [hS, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun i h1 h2 ↦
    by have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega), hA, hB]
private lemma bSymbolWeight_eq_interior_add_cross {α : Type*} [Zero α] [DecidableEq α] {b l : ℕ}
    (hb : 2 ≤ b) (hbl : b ≤ l) (u : Fin l → α) :
    bSymbolWeight b u = interiorWindowWeight b u +
      bSymbolCrossWindowWeight (rightCrossBlock b (by omega) u)
        (leftCrossBlock b (by omega) u) := by
  have : NeZero l := ⟨by omega⟩; have : NeZero (l + l) := ⟨by omega⟩
  rw [← card_filter_castAdd_append hb hbl hbl u u, bSymbolWeight_def, hammingNorm]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [show bSymbolRead b (l + l) (Fin.append u u) (Fin.castAdd l i) = bSymbolRead b l u i from by
    ext s; rw [bSymbolRead_apply_val, bSymbolRead_apply_val, Fin.val_castAdd,
      fin_append_mod u u (by have := i.isLt; have := s.isLt; omega)]; split_ifs with hsl
    · congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt hsl])
    · have hsub : i.val + s.val - l < l := by have := s.isLt; omega
      have hm : (i.val + s.val) % l = i.val + s.val - l := by
        conv_lhs => rw [show i.val + s.val = l + (i.val + s.val - l) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
      congr 1; exact Fin.ext hm.symm]
private lemma card_filter_natAdd_append_eq {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ}
    (u : Fin l → α) (v : Fin m → α) (hl : 0 < l) (hm : 0 < m) :
    (Finset.univ.filter fun j : Fin m ↦
      bSymbolRead b (l + m) (Fin.append u v) (Fin.natAdd l j) ≠ 0).card =
      (Finset.univ.filter fun j : Fin m ↦
        bSymbolRead b (m + l) (Fin.append v u) (Fin.castAdd l j) ≠ 0).card := by
  have : NeZero (l + m) := ⟨by omega⟩; have : NeZero (m + l) := ⟨by omega⟩
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [show bSymbolRead b (l + m) (Fin.append u v) (Fin.natAdd l j) =
      bSymbolRead b (m + l) (Fin.append v u) (Fin.castAdd l j) from by
    ext s; rw [bSymbolRead_apply_val, bSymbolRead_apply_val, Fin.val_natAdd, Fin.val_castAdd]
    set k := (j.val + s.val) % (m + l)
    have hk : k < l + m := by rw [Nat.add_comm]; exact Nat.mod_lt _ (by omega)
    have hmod : (l + j.val + s.val) % (l + m) = (l + k) % (l + m) := by
      rw [Nat.add_assoc, ← Nat.add_mod_mod,
        show (j.val + s.val) % (l + m) = k by rw [Nat.add_comm l m]]
    rw [show (⟨(l + j.val + s.val) % (l + m), Nat.mod_lt _ (NeZero.pos (l + m))⟩ : Fin (l + m)) =
        ⟨(l + k) % (l + m), Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod]
    by_cases hkm : k < m
    · rw [fin_append_mod u v (by omega)]; split_ifs
      · omega
      · rw [show (⟨k, Nat.mod_lt _ (NeZero.pos (m + l))⟩ : Fin (m + l)) = Fin.castAdd l ⟨k, hkm⟩
          from Fin.ext rfl, Fin.append_left]; congr 1; exact Fin.ext (by simp)
    · have hkml : k - m < l := by omega
      have hmod2 : (l + k) % (l + m) = k - m := by
        rw [show l + k = (l + m) + (k - m) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show (⟨(l + k) % (l + m), Nat.mod_lt _ (by omega)⟩ : Fin (l + m)) =
          Fin.castAdd m ⟨k - m, hkml⟩ from Fin.ext hmod2, Fin.append_left,
        show (⟨k, Nat.mod_lt _ (NeZero.pos (m + l))⟩ : Fin (m + l)) = Fin.natAdd m ⟨k - m, hkml⟩
          from Fin.ext (by simp; omega), Fin.append_right]]
private lemma bSymbolWeight_append_eq_split {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ}
    (hb : 2 ≤ b) (hbl : b ≤ l) (hbm : b ≤ m) (u : Fin l → α) (v : Fin m → α) :
    bSymbolWeight b (Fin.append u v) = interiorWindowWeight b u + interiorWindowWeight b v +
        bSymbolCrossWindowWeight (rightCrossBlock b (by omega) u)
          (leftCrossBlock b (by omega) v) +
        bSymbolCrossWindowWeight (rightCrossBlock b (by omega) v)
          (leftCrossBlock b (by omega) u) := by
  rw [bSymbolWeight_eq_sum_ind, Fin.sum_univ_add, ← Finset.card_filter, ← Finset.card_filter,
    card_filter_castAdd_append hb hbl hbm u v, card_filter_natAdd_append_eq u v (by omega)
    (by omega), card_filter_castAdd_append hb hbm hbl v u]; omega
private lemma bSymbolWeight_eq_card_of_lt {α : Type*} [Zero α] [DecidableEq α] {b m : ℕ}
    (hm0 : 1 ≤ m) (hmb : m < b) {v : Fin m → α} (hv : v ≠ 0) : bSymbolWeight b v = m := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv; have : NeZero m := ⟨by omega⟩
  have hfull : ∀ i : Fin m, bSymbolRead b m v i ≠ 0 := fun i h0 ↦ by
    have hmod : (i.val + (k₀.val + m - i.val) % m) % m = k₀.val := by
      rw [Nat.add_mod_mod, Nat.add_sub_of_le (by have := i.isLt; omega : i.val ≤ k₀.val + m),
        Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
    have hs := congrFun h0 ⟨(k₀.val + m - i.val) % m, (Nat.mod_lt _ (NeZero.pos m)).trans hmb⟩
    rw [bSymbolRead_apply_val, show (⟨_, Nat.mod_lt _ (NeZero.pos m)⟩ : Fin m) = k₀ from
      Fin.ext hmod] at hs
    exact hk₀ hs
  rw [bSymbolWeight_def, hammingNorm, Finset.eq_univ_iff_forall.mpr fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfull i⟩, Finset.card_univ, Fintype.card_fin]
private lemma bSymbolWeight_append_lt_of_ne_zero {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ}
    (hb : 2 ≤ b) (hm0 : 1 ≤ m) (hmb : m < b) (u : Fin l → α) {v : Fin m → α} (hv : v ≠ 0) :
    bSymbolWeight b (Fin.append u v) ≤ bSymbolWeight b u + bSymbolWeight b v + (b - 1) := by
  rw [bSymbolWeight_eq_card_of_lt hm0 hmb hv, bSymbolWeight_eq_sum_ind, Fin.sum_univ_add]
  have hr : (∑ j : Fin m, if bSymbolRead b (l + m) (Fin.append u v) (Fin.natAdd l j) ≠ 0
      then 1 else 0) ≤ m :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun j _ ↦ by split_ifs <;> omega).trans_eq (by simp)
  have hl : (∑ i : Fin l, if bSymbolRead b (l + m) (Fin.append u v) (Fin.castAdd m i) ≠ 0
      then 1 else 0) ≤ bSymbolWeight b u + (b - 1) := by
    let P := Finset.univ.filter fun i : Fin l ↦
      bSymbolRead b (l + m) (Fin.append u v) (Fin.castAdd m i) ≠ 0
    have hsub : P ⊆ (Finset.univ.filter fun i : Fin l ↦ bSymbolRead b l u i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin l ↦ l - (b - 1) ≤ i.val) := fun i hi ↦
      Finset.mem_union.mpr (if h : i.val < l - (b - 1) then Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [← bSymbolRead_append_castAdd_interior u v h]
                               exact (Finset.mem_filter.mp hi).2⟩)
        else Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have ht : (Finset.univ.filter fun i : Fin l ↦ l - (b - 1) ≤ i.val).card ≤ b - 1 := by
      rw [card_filter_le_val (Nat.sub_le l _)]; omega
    rw [← Finset.card_filter]; change P.card ≤ _; rw [bSymbolWeight_def, hammingNorm]; omega
  omega
/-- **Exact cyclic-splitting inequality for `Fin.append`**: for `2 ≤ b`, `b ≤ l`, and ALL `m : ℕ`,
`bSymbolWeight b (Fin.append u v) ≤ bSymbolWeight b u + bSymbolWeight b v + (b - 1)`. -/
theorem bSymbolWeight_append_le {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ} (hb : 2 ≤ b)
    (hbl : b ≤ l) (u : Fin l → α) (v : Fin m → α) :
    bSymbolWeight b (Fin.append u v) ≤ bSymbolWeight b u + bSymbolWeight b v + (b - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have heq : Fin.append u v = u ∘ ⇑(finCongr (Nat.add_zero l)).symm := by
      ext i; conv_lhs => rw [show i = Fin.castAdd 0 ⟨i.val, by omega⟩ from Fin.ext rfl]
      rw [Fin.append_left]; rfl
    rw [heq]; simp; omega
  · by_cases hbm : b ≤ m
    · rw [bSymbolWeight_append_eq_split hb hbl hbm u v,
        bSymbolWeight_eq_interior_add_cross hb hbl u, bSymbolWeight_eq_interior_add_cross hb hbm v]
      have := bSymbol_fourBlock_ineq (rightCrossBlock b (by omega) u)
        (leftCrossBlock b (by omega) v) (rightCrossBlock b (by omega) v)
        (leftCrossBlock b (by omega) u); omega
    · have hmb : m < b := by omega
      by_cases hv0 : v = 0
      · subst hv0; rw [bSymbolWeight_zero, bSymbolWeight_eq_sum_ind, Fin.sum_univ_add]
        have hr : (∑ j : Fin m, if bSymbolRead b (l + m) (Fin.append u (0 : Fin m → α))
            (Fin.natAdd l j) ≠ 0 then 1 else 0) ≤ b - 1 :=
          (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun _ _ ↦ by split_ifs <;> omega).trans
            (by simp; omega)
        have hl : (∑ i : Fin l, if bSymbolRead b (l + m) (Fin.append u (0 : Fin m → α))
            (Fin.castAdd m i) ≠ 0 then 1 else 0) ≤ bSymbolWeight b u := by
          rw [bSymbolWeight_eq_sum_ind]; refine Finset.sum_le_sum fun i _ ↦ ?_; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h1; have : NeZero l := ⟨by omega⟩; have : NeZero (l + m) := ⟨by omega⟩
            have hu0 := of_not_not h2; ext s; rw [bSymbolRead_apply_val, Fin.val_castAdd]
            have : i.val + s.val < l + b := by have := i.isLt; have := s.isLt; omega
            by_cases hlt1 : i.val + s.val < l
            · rw [fin_append_mod u (0 : Fin m → α) (by omega)]; split_ifs
              have hsu := congrFun hu0 s; rw [bSymbolRead_apply_val] at hsu
              exact (hsu.symm.trans (congrArg u (Fin.ext (by simp [Nat.mod_eq_of_lt hlt1])))).symm
            · by_cases hlt2 : i.val + s.val < l + m
              · rw [fin_append_mod u (0 : Fin m → α) hlt2]; split_ifs; rfl
              · have hm_lm : (i.val + s.val) % (l + m) = (i.val + s.val - (l + m)) % (l + m) :=
                  Nat.mod_eq_sub_mod (by omega)
                rw [show (⟨_, Nat.mod_lt _ (NeZero.pos (l + m))⟩ : Fin (l + m)) =
                  ⟨_, Nat.mod_lt _ (by omega)⟩ from Fin.ext hm_lm, fin_append_mod u 0 (by omega)]
                split_ifs with hlt3
                · have hsu := congrFun hu0 ⟨s.val - m, by have := s.isLt; omega⟩
                  rw [bSymbolRead_apply_val] at hsu
                  have hm_l : (i.val + (s.val - m)) % l = i.val + s.val - (l + m) := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                  exact (hsu.symm.trans (congrArg u (Fin.ext hm_l))).symm
                · exfalso; omega
          · exact Nat.zero_le _
          · exact le_rfl
        omega
      · exact bSymbolWeight_append_lt_of_ne_zero hb hm_pos hmb u hv0
/-- **Zero-prefix cyclic-splitting inequality for `Fin.append`**: for `2 ≤ b`, `b ≤ l`, and ALL
`m : ℕ`, `bSymbolWeight b (Fin.append (0 : Fin l → α) v) ≤ bSymbolWeight b v + (b - 1)`. -/
theorem bSymbolWeight_append_zero_le {α : Type*} [Zero α] [DecidableEq α] {b l m : ℕ} (hb : 2 ≤ b)
    (hbl : b ≤ l) (v : Fin m → α) :
    bSymbolWeight b (Fin.append (0 : Fin l → α) v) ≤ bSymbolWeight b v + (b - 1) := by
  have h := bSymbolWeight_append_le hb hbl (0 : Fin l → α) v
  simp only [bSymbolWeight_zero, zero_add] at h; exact h
private def diffInd {n : ℕ} {α : Type*} [DecidableEq α] (x y : Fin n → α) : Fin n → Fin 2 :=
  fun i ↦ if x i = y i then 0 else 1
private lemma bSymbolDist_eq_bSymbolWeight_diffInd {b n : ℕ} {α : Type*} [DecidableEq α]
    (x y : Fin n → α) : bSymbolDist b x y = bSymbolWeight b (diffInd x y) := by
  rw [bSymbolDist_def, bSymbolWeight_def, hammingDist, hammingNorm]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun heq ↦ funext fun j ↦ ?_, fun heq ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun heq j; rw [bSymbolRead_apply] at hj ⊢; simp [diffInd, hj]
  · have hj := congrFun heq j; simp only [bSymbolRead_apply, Pi.zero_apply, diffInd] at hj
    by_contra hne; simp only [bSymbolRead_apply] at hne; simp [hne] at hj
private lemma diffInd_append {l m : ℕ} {α : Type*} [DecidableEq α] (u₁ u₂ : Fin l → α)
    (v₁ v₂ : Fin m → α) : diffInd (Fin.append u₁ v₁) (Fin.append u₂ v₂) =
      Fin.append (diffInd u₁ u₂) (diffInd v₁ v₂) := by
  ext p; by_cases hp : p.val < l
  · rw [show p = Fin.castAdd m ⟨p.val, hp⟩ from Fin.ext rfl, Fin.append_left, diffInd, diffInd,
      Fin.append_left, Fin.append_left]
  · have hsub : p.val - l < m := by have := p.isLt; omega
    rw [show p = Fin.natAdd l ⟨p.val - l, hsub⟩ from Fin.ext (by simp; omega), Fin.append_right,
      diffInd, diffInd, Fin.append_right, Fin.append_right]
private lemma bSymbolDist_comp_finCongr {α : Type*} [DecidableEq α] {b l m : ℕ} (h : l = m)
    (x y : Fin l → α) :
    bSymbolDist b (x ∘ ⇑(finCongr h).symm) (y ∘ ⇑(finCongr h).symm) = bSymbolDist b x y := by
  subst h; simp
/-- **Division-free $b$-symbol recurrence bound**. -/
theorem maxBSymbolCodeCard_recurrence_mul_le {b q n d m r : ℕ}
    (hb : 2 ≤ b) (hbr : b ≤ d - 2 * r) (hrn : d - 2 * r ≤ n - m) (hq : 1 ≤ q) :
    maxBSymbolCodeCard b q n d * bSymbolBallVolume b q m r ≤
      q ^ m * maxBSymbolCodeCard b q (n - m) (d - 2 * r - b + 1) := by
  classical
  have : NeZero q := ⟨by omega⟩; let l := n - m
  have hlm : l + m = n := Nat.sub_add_cancel (by omega); have hbl : b ≤ l := hbr.trans hrn
  obtain ⟨C₀, -, hsep₀, hcard₀⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n d
  let e : (Fin n → Fin q) ≃ (Fin (l + m) → Fin q) :=
    ⟨fun x ↦ x ∘ ⇑(finCongr hlm), fun y ↦ y ∘ ⇑(finCongr hlm.symm),
      fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
  let C : Finset (Fin (l + m) → Fin q) := C₀.image e
  have hC_sep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y := fun x hx y hy hxy ↦ by
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    have hc (z : Fin n → Fin q) : e z = z ∘ ⇑(finCongr hlm.symm).symm := rfl
    rw [hc x₀, hc y₀, bSymbolDist_comp_finCongr]
    exact hsep₀ x₀ hx₀ y₀ hy₀ (fun h ↦ hxy (congrArg e h))
  let ρ : (Fin (l + m) → Fin q) → (Fin m → Fin q) := fun x j ↦ x (Fin.natAdd l j)
  let ρ' : (Fin (l + m) → Fin q) → (Fin l → Fin q) := fun x i ↦ x (Fin.castAdd m i)
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin q))
    (fun a ↦ (C.filter fun c ↦ ρ c ∈ bSymbolBall b a r).card) Finset.univ_nonempty
  let C' := C.filter fun c ↦ ρ c ∈ bSymbolBall b a₀ r
  have havg : C.card * bSymbolBallVolume b q m r ≤ q ^ m * C'.card := by
    have hsum : ∑ a : Fin m → Fin q, (C.filter fun c ↦ ρ c ∈ bSymbolBall b a r).card =
        C.card * bSymbolBallVolume b q m r := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have h1 (c : Fin (l + m) → Fin q) :
          (∑ a : Fin m → Fin q, if ρ c ∈ bSymbolBall b a r then (1 : ℕ) else 0) =
            bSymbolBallVolume b q m r := by
        rw [show (∑ a : Fin m → Fin q, if ρ c ∈ bSymbolBall b a r then (1 : ℕ) else 0) =
            (Finset.univ.filter fun a ↦ a ∈ bSymbolBall b (ρ c) r).card from by
          simp only [Finset.card_filter, mem_bSymbolBall, bSymbolDist_comm],
          Finset.filter_mem_eq_inter, Finset.univ_inter, card_bSymbolBall, Fintype.card_fin]
      simp_rw [h1, Finset.sum_const, smul_eq_mul]
    calc C.card * bSymbolBallVolume b q m r
        = ∑ a : Fin m → Fin q, (C.filter fun c ↦ ρ c ∈ bSymbolBall b a r).card := hsum.symm
      _ ≤ ∑ _a : Fin m → Fin q, C'.card := Finset.sum_le_sum ha₀
      _ = q ^ m * C'.card := by simp [Finset.card_univ, Fintype.card_pi]
  have happ (x : Fin (l + m) → Fin q) : Fin.append (ρ' x) (ρ x) = x := by
    ext p; by_cases hp : p.val < l
    · rw [show p = Fin.castAdd m ⟨p.val, hp⟩ from Fin.ext rfl, Fin.append_left]
    · rw [show p = Fin.natAdd l ⟨p.val - l, by have := p.isLt; omega⟩
        from Fin.ext (by simp; omega), Fin.append_right]
  have hρ : ∀ x ∈ C', ∀ y ∈ C', bSymbolDist b (ρ x) (ρ y) ≤ 2 * r := fun x hx y hy ↦ by
    have := mem_bSymbolBall.mp (Finset.mem_filter.mp hx).2
    have := mem_bSymbolBall.mp (Finset.mem_filter.mp hy).2
    have := bSymbolDist_triangle b (ρ x) a₀ (ρ y); rw [bSymbolDist_comm b a₀ (ρ x)] at *; omega
  have hinj : Set.InjOn ρ' C' := fun x hx y hy heq ↦ by_contra fun hxy ↦ by
    have := hC_sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
    have hle : bSymbolDist b (Fin.append (ρ' x) (ρ x)) (Fin.append (ρ' x) (ρ y)) ≤
        bSymbolDist b (ρ x) (ρ y) + (b - 1) := by
      simp only [bSymbolDist_eq_bSymbolWeight_diffInd, diffInd_append,
        show diffInd (ρ' x) (ρ' x) = 0 from funext fun _ ↦ by simp [diffInd]]
      exact bSymbolWeight_append_zero_le hb hbl _
    rw [happ x, heq, happ y] at hle; have := hρ x hx y hy; omega
  have hsep'' : ∀ u ∈ C'.image ρ', ∀ v ∈ C'.image ρ',
      u ≠ v → d - 2 * r - b + 1 ≤ bSymbolDist b u v := fun u hu v hv huv ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have := hC_sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
      (fun h ↦ huv (congrArg ρ' h))
    have hle : bSymbolDist b (Fin.append (ρ' x) (ρ x)) (Fin.append (ρ' y) (ρ y)) ≤
        bSymbolDist b (ρ' x) (ρ' y) + bSymbolDist b (ρ x) (ρ y) + (b - 1) := by
      simp only [bSymbolDist_eq_bSymbolWeight_diffInd, diffInd_append]
      exact bSymbolWeight_append_le hb hbl _ _
    rw [happ x, happ y] at hle; have := hρ x hx y hy; omega
  calc maxBSymbolCodeCard b q n d * bSymbolBallVolume b q m r
      = C.card * bSymbolBallVolume b q m r := by
        rw [Finset.card_image_of_injective C₀ e.injective, hcard₀]
    _ ≤ q ^ m * C'.card := havg
    _ = q ^ m * (C'.image ρ').card := by rw [Finset.card_image_of_injOn hinj]
    _ ≤ q ^ m * maxBSymbolCodeCard b q l (d - 2 * r - b + 1) :=
      Nat.mul_le_mul_left _ (card_le_maxBSymbolCodeCard (Fintype.card_fin q) hsep'')
/-- **Real-valued $b$-symbol recurrence bound**. -/
theorem maxBSymbolCodeCard_recurrence_le {b q n d m r : ℕ}
    (hb : 2 ≤ b) (hbr : b ≤ d - 2 * r) (hrn : d - 2 * r ≤ n - m) (hq : 1 ≤ q) :
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (q : ℝ) ^ m / (bSymbolBallVolume b q m r : ℝ) *
        (maxBSymbolCodeCard b q (n - m) (d - 2 * r - b + 1) : ℝ) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast bSymbolBallVolume_pos b hq m r)]
  exact_mod_cast maxBSymbolCodeCard_recurrence_mul_le hb hbr hrn hq
end RecurrenceBound

/-! ### 3. $b$-Symbol Code-Size Bounds -/
section BSymbolCodeSizeBounds
private lemma bSymbolDist_piCongrRight {b n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (τ : Fin n → (α ≃ β)) (x y : Fin n → α) :
    bSymbolDist b (Equiv.piCongrRight τ x) (Equiv.piCongrRight τ y) = bSymbolDist b x y := by
  rw [bSymbolDist_def, bSymbolDist_def, hammingDist, hammingDist]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  refine not_congr ⟨fun heq ↦ funext fun j ↦ ?_, fun heq ↦ funext fun j ↦ ?_⟩
  · have hj := congrFun heq j; simp only [bSymbolRead_apply, Equiv.piCongrRight_apply,
      Pi.map_apply] at hj; exact (τ (((cyclicShiftPerm n) ^ j.val) i)).injective hj
  · exact congrArg (τ (((cyclicShiftPerm n) ^ j.val) i)) (congrFun heq j)
private lemma pairwiseDisjoint_bSymbolBall_of_dist {b n t d : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] {C : Finset (Fin n → α)} (hd : 2 * t + 1 ≤ d)
    (hsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ bSymbolDist b x y) :
    (C : Set (Fin n → α)).PairwiseDisjoint fun c ↦ bSymbolBall b c t := fun c₁ h1 c₂ h2 hne ↦
  Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
    have := mem_bSymbolBall.mp hy1; have := mem_bSymbolBall.mp hy2; have := hsep c₁ h1 c₂ h2 hne
    have := bSymbolDist_triangle b c₁ y c₂; rw [bSymbolDist_comm b y c₂] at *; omega
private lemma maxBSymbolCodeCard_zero_alphabet (b n d : ℕ) (hn : 0 < n) :
    maxBSymbolCodeCard b 0 n d = 0 := by
  classical
  rw [maxBSymbolCodeCard_def]; exact Finset.sup_eq_zero.mpr fun C hC ↦
    by obtain ⟨⟨x, -⟩, -⟩ := (Finset.mem_filter.mp hC).2; exact Fin.elim0 (x ⟨0, hn⟩)
private lemma maxBSymbolCodeCard_mul_bSymbolBallVolume_le (b q n t : ℕ) :
    maxBSymbolCodeCard b q n (2 * t + 1) * bSymbolBallVolume b q n t ≤ q ^ n := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · classical
      have h1 : maxBSymbolCodeCard b 0 0 (2 * t + 1) ≤ 1 := by
        rw [maxBSymbolCodeCard_def]; exact Finset.sup_le fun C _ ↦ by
          simpa using (Finset.card_le_univ C).trans_eq (by simp)
      simpa [bSymbolBallVolume_def] using h1
    · simp [maxBSymbolCodeCard_zero_alphabet b n _ hn]
  · have : NeZero q := ⟨by omega⟩
    obtain ⟨C, -, hsep, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n (2 * t + 1)
    rw [← hcard, show C.card * bSymbolBallVolume b q n t = (C.biUnion fun c ↦
      bSymbolBall b c t).card from by
      rw [Finset.card_biUnion (pairwiseDisjoint_bSymbolBall_of_dist le_rfl hsep)]
      simp [Fintype.card_fin]]
    exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_pi])
/-- **Division-free Even-Distance $b$-Symbol Johnson Bound**. -/
theorem maxBSymbolCodeCard_even_johnson_mul_le (b q n t : ℕ) :
    maxBSymbolCodeCard b q n (2 * t + 2) *
        (bSymbolBallVolume b q n t * maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) +
          bSymbolSphereVolume b q n (t + 1)) ≤
      q ^ n * maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [bSymbolSphereVolume_def]
    · simp [maxBSymbolCodeCard_zero_alphabet b n _ hn]
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, -, hsep, hcard⟩ := exists_bSymbolCode_card_eq_maxBSymbolCodeCard b hq n (2 * t + 2)
  let U : Finset (Fin n → Fin q) := C.biUnion fun c ↦ bSymbolBall b c t
  let R : Finset (Fin n → Fin q) := Finset.univ \ U
  have hU : U.card = C.card * bSymbolBallVolume b q n t := by
    rw [Finset.card_biUnion (pairwiseDisjoint_bSymbolBall_of_dist (by omega) hsep)]
    simp [Fintype.card_fin]
  have hUR : U.card + R.card = q ^ n := by
    have hp := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hp; rw [← hp, add_comm]
  have hP_left : ((C ×ˢ R).filter fun p ↦ bSymbolDist b p.1 p.2 = t + 1).card =
      C.card * bSymbolSphereVolume b q n (t + 1) := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_congr rfl (fun c hc ↦ by
      have heq : R.filter (fun y ↦ bSymbolDist b c y = t + 1) = bSymbolSphere b c (t + 1) := by
        ext y; simp only [Finset.mem_filter, R, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_bSymbolSphere, U, Finset.mem_biUnion, mem_bSymbolBall]
        refine ⟨fun h ↦ h.2, fun hy ↦ ⟨fun ⟨c', hc', hyc'⟩ ↦ ?_, hy⟩⟩
        by_cases hcc' : c' = c
        · subst hcc'; omega
        · have := hsep c' hc' c hc hcc'; have := bSymbolDist_triangle b c' y c
          rw [bSymbolDist_comm b y c, hy] at *; omega
      rw [← Finset.card_filter, heq, card_bSymbolSphere, Fintype.card_fin]),
      Finset.sum_const, smul_eq_mul]
  let A := maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1)
  have hP_right : ((C ×ˢ R).filter fun p ↦ bSymbolDist b p.1 p.2 = t + 1).card ≤ R.card * A := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine (Finset.sum_le_sum (g := fun _ ↦ A) fun y _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const])
    rw [← Finset.card_filter]
    let Φ : (Fin n → Fin q) ≃ (Fin n → Fin q) := Equiv.piCongrRight fun i ↦ Equiv.swap (y i) 0
    have hΦy : Φ y = 0 := by ext i; simp [Φ]
    rw [← Finset.card_image_of_injective _ Φ.injective]
    refine card_le_maxBSymbolConstWeightCodeCard (Fintype.card_fin q) (fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      rw [← bSymbolDist_zero_right, ← hΦy, bSymbolDist_piCongrRight]
      exact (Finset.mem_filter.mp hc).2) (fun x hx z hz hxz ↦ by
      rcases Finset.mem_image.mp hx with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨c₂, hc₂, rfl⟩; rw [bSymbolDist_piCongrRight]
      exact hsep c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1
        (fun h ↦ hxz (congrArg Φ h)))
  rw [← hcard]; calc C.card * (bSymbolBallVolume b q n t * A + bSymbolSphereVolume b q n (t + 1))
      = (C.card * bSymbolBallVolume b q n t) * A +
          C.card * bSymbolSphereVolume b q n (t + 1) := by ring
    _ ≤ U.card * A + R.card * A := by rw [← hU, ← hP_left]; exact Nat.add_le_add_left hP_right _
    _ = q ^ n * A := by rw [← add_mul, hUR]
/-- **Even-Distance $b$-Symbol Johnson Bound** in `ℝ` for `1 ≤ q`. -/
theorem maxBSymbolCodeCard_even_johnson_le {b q n t : ℕ} (hq : 1 ≤ q) :
    (maxBSymbolCodeCard b q n (2 * t + 2) : ℝ) ≤
      (q : ℝ) ^ n / ((bSymbolBallVolume b q n t : ℝ) +
        (bSymbolSphereVolume b q n (t + 1) : ℝ) /
          (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ)) := by
  have hvol : (0 : ℝ) < bSymbolBallVolume b q n t := by
    exact_mod_cast bSymbolBallVolume_pos b hq n t
  by_cases hsph : 0 < bSymbolSphereVolume b q n (t + 1)
  · have hA : (0 : ℝ) < maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) := by
      exact_mod_cast maxBSymbolConstWeightCodeCard_pos b hq n (2 * t + 2) (t + 1) hsph
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (bSymbolBallVolume b q n t : ℝ) +
      (bSymbolSphereVolume b q n (t + 1) : ℝ) /
        (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ))]
    refine le_of_mul_le_mul_right ?_ hA
    calc (maxBSymbolCodeCard b q n (2 * t + 2) : ℝ) * ((bSymbolBallVolume b q n t : ℝ) +
            (bSymbolSphereVolume b q n (t + 1) : ℝ) /
              (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ)) *
          (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ)
        = (maxBSymbolCodeCard b q n (2 * t + 2) : ℝ) * ((bSymbolBallVolume b q n t : ℝ) *
            (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ) +
            (bSymbolSphereVolume b q n (t + 1) : ℝ)) := by field_simp
      _ ≤ (q : ℝ) ^ n * (maxBSymbolConstWeightCodeCard b q n (2 * t + 2) (t + 1) : ℝ) := by
          exact_mod_cast maxBSymbolCodeCard_even_johnson_mul_le b q n t
  · rw [show bSymbolSphereVolume b q n (t + 1) = 0 by omega, Nat.cast_zero, zero_div, add_zero,
      le_div_iff₀ hvol]
    exact_mod_cast (Nat.mul_le_mul_right _ (maxBSymbolCodeCard_mono_dist b q n
      (by omega : 2 * t + 1 ≤ 2 * t + 2))).trans
      (maxBSymbolCodeCard_mul_bSymbolBallVolume_le b q n t)

/-- **Real-valued Restricted Johnson Bound** for constant-$b$-symbol-weight codes. -/
theorem maxBSymbolConstWeightCodeCard_cast_le_restrictedJohnson {b q n d w : ℕ}
    (hb : 1 ≤ b) (hn : 0 < n) (hq : 1 < q)
    (hden : 0 < (d : ℝ) - 2 * w + (q : ℝ) ^ b * w ^ 2 / (((q : ℝ) ^ b - 1) * n)) :
    (maxBSymbolConstWeightCodeCard b q n d w : ℝ) ≤
      (d : ℝ) / ((d : ℝ) - 2 * w + (q : ℝ) ^ b * w ^ 2 / (((q : ℝ) ^ b - 1) * n)) := by
  have hcw : (maxBSymbolConstWeightCodeCard b q n d w : ℝ) ≤
      (maxHammingConstWeightCodeCard (q ^ b) n d w : ℝ) := by
    exact_mod_cast maxBSymbolConstWeightCodeCard_le_maxHammingConstWeightCodeCard_pow
      hb (by omega) n d w
  have hqb : 1 < q ^ b := one_lt_pow₀ hq (by omega)
  exact hcw.trans <| by
    simpa using maxHammingConstWeightCodeCard_cast_le_restrictedJohnson
      (q := q ^ b) (n := n) (d := d) (w := w) hn hqb (by simpa using hden)
/-- **Floor Restricted Johnson Bound** for constant-$b$-symbol-weight codes. -/
theorem maxBSymbolConstWeightCodeCard_le_restrictedJohnson {b q n d w : ℕ}
    (hb : 1 ≤ b) (hn : 0 < n) (hq : 1 < q)
    (hden : 0 < (d : ℝ) - 2 * w + (q : ℝ) ^ b * w ^ 2 / (((q : ℝ) ^ b - 1) * n)) :
    maxBSymbolConstWeightCodeCard b q n d w ≤ Nat.floor
      ((d : ℝ) / ((d : ℝ) - 2 * w + (q : ℝ) ^ b * w ^ 2 / (((q : ℝ) ^ b - 1) * n))) :=
  Nat.le_floor (maxBSymbolConstWeightCodeCard_cast_le_restrictedJohnson hb hn hq hden)
/-- **Division-free $q$-ary $b$-symbol Plotkin bound**. -/
theorem maxBSymbolCodeCard_plotkin_mul_le {b q n d : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (h : (q ^ b - 1) * n < q ^ b * d) :
    maxBSymbolCodeCard b q n d * (q ^ b * d - (q ^ b - 1) * n) ≤ q ^ b * d :=
  (Nat.mul_le_mul_right _ (maxBSymbolCodeCard_le_maxHammingCodeCard_pow hb hq n d)).trans
    (maxHammingCodeCard_plotkin_mul_le h)
/-- **Real-valued $q$-ary $b$-symbol Plotkin bound**. -/
theorem maxBSymbolCodeCard_plotkin_le {b q n d : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q)
    (h : (1 - (q : ℝ) ^ (-(b : ℤ))) * n < d) :
    (maxBSymbolCodeCard b q n d : ℝ) ≤ (d : ℝ) / ((d : ℝ) - (1 - (q : ℝ) ^ (-(b : ℤ))) * n) := by
  have hqb_pos : (0 : ℝ) < (q : ℝ) ^ b := by positivity
  have hr : (1 : ℝ) - (q : ℝ) ^ (-(b : ℤ)) = ((q : ℝ) ^ b - 1) / (q : ℝ) ^ b := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have hqb1 : 1 ≤ q ^ b := Nat.one_le_pow b q (by omega)
  have hlt : (q ^ b - 1) * n < q ^ b * d := by
    exact_mod_cast (by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqb1, Nat.cast_pow, Nat.cast_one]
      rw [hr, div_mul_eq_mul_div, div_lt_iff₀ hqb_pos] at h; linarith :
      (((q ^ b - 1) * n : ℕ) : ℝ) < ((q ^ b * d : ℕ) : ℝ))
  have hmul : (maxBSymbolCodeCard b q n d : ℝ) * ((q : ℝ) ^ b * d - ((q : ℝ) ^ b - 1) * n) ≤
      (q : ℝ) ^ b * d := by
    have hm : (maxBSymbolCodeCard b q n d : ℝ) * ((q ^ b * d - (q ^ b - 1) * n : ℕ) : ℝ) ≤
        ((q ^ b * d : ℕ) : ℝ) := by
      exact_mod_cast maxBSymbolCodeCard_plotkin_mul_le hb (by omega) hlt
    rwa [Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqb1,
      Nat.cast_pow, Nat.cast_one] at hm
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < d - (1 - (q : ℝ) ^ (-(b : ℤ))) * n)]
  exact le_of_mul_le_mul_left (by
    calc (q : ℝ) ^ b * ((maxBSymbolCodeCard b q n d : ℝ) *
          ((d : ℝ) - (1 - (q : ℝ) ^ (-(b : ℤ))) * n))
        = (maxBSymbolCodeCard b q n d : ℝ) * ((q : ℝ) ^ b * d - ((q : ℝ) ^ b - 1) * n) := by
          rw [hr]; field_simp
      _ ≤ (q : ℝ) ^ b * d := hmul) hqb_pos
/-- **Floor $q$-ary $b$-symbol Plotkin bound**. -/
theorem maxBSymbolCodeCard_plotkin_floor_le {b q n d : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q)
    (h : (1 - (q : ℝ) ^ (-(b : ℤ))) * n < d) : maxBSymbolCodeCard b q n d ≤
      Nat.floor ((d : ℝ) / ((d : ℝ) - (1 - (q : ℝ) ^ (-(b : ℤ))) * n)) :=
  Nat.le_floor (maxBSymbolCodeCard_plotkin_le hb hq h)
/-- **Division-free $b$-symbol sphere-packing bound**. -/
theorem maxBSymbolCodeCard_spherePacking_mul_le {b q n d : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hd : 1 ≤ d) :
    maxBSymbolCodeCard b q n d * hammingBallVolume (q ^ b) n ((d - 1) / 2) ≤ q ^ (b * n) := by
  have hsp := maxHammingCodeCard_mul_hammingBallVolume_le (q ^ b) n ((d - 1) / 2)
  rw [← pow_mul] at hsp
  exact (Nat.mul_le_mul_right _ ((maxBSymbolCodeCard_mono_dist b q n
    (by omega : 2 * ((d - 1) / 2) + 1 ≤ d)).trans
    (maxBSymbolCodeCard_le_maxHammingCodeCard_pow hb hq n _))).trans hsp
/-- **$b$-symbol sphere-packing bound** in `ℝ`. -/
theorem maxBSymbolCodeCard_spherePacking_le {b q n d : ℕ} (hb : 1 ≤ b) (hq : 1 ≤ q) (hd : 1 ≤ d) :
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      (q : ℝ) ^ (b * n) / (hammingBallVolume (q ^ b) n ((d - 1) / 2) : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hammingBallVolume_pos (q ^ b) n ((d - 1) / 2))]
  exact_mod_cast maxBSymbolCodeCard_spherePacking_mul_le hb hq hd
/-- **$b$-symbol Elias bound**. -/
theorem maxBSymbolCodeCard_elias_le {b q n d w : ℕ} (hb : 1 ≤ b) (hn : 0 < n) (hq : 2 ≤ q)
    (hwr : (w : ℝ) ≤ (1 - (q : ℝ) ^ (-(b : ℤ))) * n)
    (hden : 0 < (w : ℝ) ^ 2 - 2 * (1 - (q : ℝ) ^ (-(b : ℤ))) * n * w +
      (1 - (q : ℝ) ^ (-(b : ℤ))) * n * d) :
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      ((1 - (q : ℝ) ^ (-(b : ℤ))) * n * d / ((w : ℝ) ^ 2 - 2 * (1 - (q : ℝ) ^ (-(b : ℤ))) * n * w +
          (1 - (q : ℝ) ^ (-(b : ℤ))) * n * d)) *
        ((q : ℝ) ^ (b * n) / (hammingBallVolume (q ^ b) n w : ℝ)) := by
  have hinv : ((q ^ b : ℕ) : ℝ)⁻¹ = (q : ℝ) ^ (-(b : ℤ)) := by
    rw [Nat.cast_pow, zpow_neg, zpow_natCast]
  have hpow : (((q ^ b : ℕ) : ℝ)) ^ n = (q : ℝ) ^ (b * n) := by rw [Nat.cast_pow, ← pow_mul]
  have hel := maxHammingCodeCard_elias_le (q := q ^ b) (n := n) (d := d) (w := w) hn
    (one_lt_pow₀ hq (by omega)) (by simpa [hinv] using hwr) (by simpa [hinv] using hden)
  rw [hinv, hpow] at hel
  exact (by exact_mod_cast maxBSymbolCodeCard_le_maxHammingCodeCard_pow hb (by omega) n d :
    (maxBSymbolCodeCard b q n d : ℝ) ≤ _).trans hel
/-- **True $b$-symbol Gilbert–Varshamov lower bound** (division-free). -/
theorem pow_le_maxBSymbolCodeCard_mul_bSymbolBallVolume (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    q ^ n ≤ maxBSymbolCodeCard b q n d * bSymbolBallVolume b q n (d - 1) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let fam := Finset.univ.filter fun S : Finset (Fin n → Fin q) ↦
    S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ bSymbolDist b x y
  obtain ⟨S, hS_mem, hS_max⟩ := fam.exists_max_image Finset.card ⟨{(0 : Fin n → Fin q)},
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, fun x hx y hy hxy ↦ by
      simp only [Finset.mem_singleton] at hx hy; subst hx hy; exact absurd rfl hxy⟩⟩
  obtain ⟨-, hS_sep⟩ := (Finset.mem_filter.mp hS_mem).2
  have huniv : S.biUnion (fun c ↦ bSymbolBall b c (d - 1)) =
      (Finset.univ : Finset (Fin n → Fin q)) := by
    refine Finset.eq_univ_iff_forall.mpr fun y ↦ Finset.mem_biUnion.mpr ?_
    by_contra hnot; push Not at hnot
    have hy : y ∉ S := fun h ↦ hnot y h (self_mem_bSymbolBall b y (d - 1))
    have hle := hS_max (insert y S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.insert_nonempty y S, fun u hu v hv huv ↦ by
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact False.elim (huv rfl)
      · have := mt mem_bSymbolBall.mpr (hnot v hvS); rw [bSymbolDist_comm]; omega
      · have := mt mem_bSymbolBall.mpr (hnot u huS); omega
      · exact hS_sep u huS v hvS huv⟩)
    rw [Finset.card_insert_of_notMem hy] at hle; omega
  calc q ^ n = (Finset.univ : Finset (Fin n → Fin q)).card := by
        simp [Fintype.card_pi, Fintype.card_fin]
    _ = (S.biUnion fun c ↦ bSymbolBall b c (d - 1)).card := by rw [huniv]
    _ ≤ ∑ c ∈ S, (bSymbolBall b c (d - 1)).card := Finset.card_biUnion_le
    _ = S.card * bSymbolBallVolume b q n (d - 1) := by simp [Fintype.card_fin]
    _ ≤ maxBSymbolCodeCard b q n d * bSymbolBallVolume b q n (d - 1) :=
        Nat.mul_le_mul_right _ (card_le_maxBSymbolCodeCard (Fintype.card_fin q) hS_sep)

/-- **True $b$-symbol Gilbert–Varshamov lower bound** (real quotient). -/
theorem div_bSymbolBallVolume_le_maxBSymbolCodeCard (b : ℕ) {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    (q : ℝ) ^ n / (bSymbolBallVolume b q n (d - 1) : ℝ) ≤ (maxBSymbolCodeCard b q n d : ℝ) := by
  have hvol : (0 : ℝ) < bSymbolBallVolume b q n (d - 1) := by
    exact_mod_cast bSymbolBallVolume_pos b hq n (d - 1)
  rw [div_le_iff₀ hvol]; exact_mod_cast pow_le_maxBSymbolCodeCard_mul_bSymbolBallVolume b hq n hd
end BSymbolCodeSizeBounds

/-! ### 4. Simplex-Code Concatenation and $b$-Symbol Linear Programming Bound -/
section SimplexConcatAndLP
/-- Linear isomorphism `(Fin b → F) ≃ₗ[F] simplexCode F (Fin b → F)`. -/
noncomputable def simplexEncode (F : Type*) [Field F] (b : ℕ) :
    (Fin b → F) ≃ₗ[F] simplexCode F (Fin b → F) :=
  (Pi.basisFun F (Fin b)).toDualEquiv.trans (simplexEncodingEquiv F (Fin b → F))
/-- Definitional expansion of `TauCeti.simplexEncode`. -/
theorem simplexEncode_def (F : Type*) [Field F] (b : ℕ) : simplexEncode F b =
    (Pi.basisFun F (Fin b)).toDualEquiv.trans (simplexEncodingEquiv F (Fin b → F)) := rfl
/-- The simplex-concatenated linear map
`(Fin n → F) →ₗ[F] (Fin n × Projectivization F (Fin b → F) → F)`. -/
noncomputable def bSymbolSimplexConcat (F : Type*) [Field F] (b n : ℕ) :
    (Fin n → F) →ₗ[F] (Fin n × Projectivization F (Fin b → F) → F) where
  toFun c ip :=
    (simplexEncode F b (bSymbolRead b n c ip.1) : Projectivization F (Fin b → F) → F) ip.2
  map_add' x y := by ext ⟨i, p⟩; simp
  map_smul' r x := by ext ⟨i, p⟩; simp
/-- Definitional expansion of `TauCeti.bSymbolSimplexConcat`. -/
theorem bSymbolSimplexConcat_def (F : Type*) [Field F] (b n : ℕ) (c : Fin n → F) :
    bSymbolSimplexConcat F b n c = fun ip ↦
      (simplexEncode F b (bSymbolRead b n c ip.1) : Projectivization F (Fin b → F) → F) ip.2 := rfl
/-- Coordinate evaluation of `TauCeti.bSymbolSimplexConcat`. -/
@[simp, grind =]
theorem bSymbolSimplexConcat_apply (F : Type*) [Field F] (b n : ℕ) (c : Fin n → F)
    (ip : Fin n × Projectivization F (Fin b → F)) : bSymbolSimplexConcat F b n c ip =
      (simplexEncode F b (bSymbolRead b n c ip.1) : Projectivization F (Fin b → F) → F) ip.2 := rfl
/-- The coordinate length of the simplex-concatenated code is `((|F|^b - 1) / (|F| - 1)) * n`. -/
theorem card_bSymbolSimplexConcat_coords (F : Type*) [Field F] [Fintype F] (b n : ℕ)
    [Fintype (Projectivization F (Fin b → F))] :
    Fintype.card (Fin n × Projectivization F (Fin b → F)) =
      ((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Fintype.card_eq_nat_card,
    Projectivization.card'' F (Fin b → F), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Constant-weight scaling under simplex concatenation**. -/
theorem hammingNorm_bSymbolSimplexConcat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} [Fintype (Projectivization F (Fin b → F))] (c : Fin n → F) :
    hammingNorm (bSymbolSimplexConcat F b n c) = Fintype.card F ^ (b - 1) * bSymbolWeight b c := by
  classical
  rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, bSymbolWeight_def, hammingNorm,
    Finset.card_filter, mul_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : bSymbolRead b n c i = 0
  · simp [hi, bSymbolSimplexConcat_apply]
  · have : Nontrivial (Fin b → F) := ⟨⟨bSymbolRead b n c i, 0, hi⟩⟩
    have hnorm := hammingNorm_eq_of_mem_simplexCode (simplexEncode F b _).property
      (fun h0 ↦ hi <| (simplexEncode F b).injective (Subtype.ext (by simpa using h0)))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnorm
    simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
    rw [← hnorm, hammingNorm, Finset.card_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : (simplexEncode F b (bSymbolRead b n c i) :
        Projectivization F (Fin b → F) → F) p = 0 <;> simp [hp, bSymbolSimplexConcat_apply]
/-- **Distance scaling under simplex concatenation**. -/
theorem hammingDist_bSymbolSimplexConcat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} [Fintype (Projectivization F (Fin b → F))] (u v : Fin n → F) :
    hammingDist (bSymbolSimplexConcat F b n u) (bSymbolSimplexConcat F b n v) =
      Fintype.card F ^ (b - 1) * bSymbolDist b u v := by
  rw [hammingDist_eq_hammingNorm_sub, ← map_sub, hammingNorm_bSymbolSimplexConcat,
    bSymbolDist_eq_bSymbolWeight_sub]
/-- For `1 ≤ b`, `bSymbolSimplexConcat F b n` is injective. -/
theorem bSymbolSimplexConcat_injective {F : Type*} [Field F] {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    Function.Injective (bSymbolSimplexConcat F b n) := fun _ _ huv ↦
  bSymbolRead_injective hb n F (funext fun i ↦ (simplexEncode F b).injective (Subtype.ext
    (funext fun p ↦ congrFun huv (i, p))))
/-- The number of ordered pairs `(x, y) ∈ C × C` at $b$-symbol distance `i`. -/
def bSymbolDistCount (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) (i : ℕ) : ℕ :=
  ((C ×ˢ C).filter fun p ↦ bSymbolDist b p.1 p.2 = i).card
/-- Definitional expansion of `TauCeti.bSymbolDistCount`. -/
theorem bSymbolDistCount_def (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (C : Finset (Fin n → α))
    (i : ℕ) : bSymbolDistCount b C i = ((C ×ˢ C).filter fun p ↦ bSymbolDist b p.1 p.2 = i).card :=
  rfl
/-- For `1 ≤ b`, `bSymbolDistCount b C 0 = C.card`. -/
@[simp]
theorem bSymbolDistCount_zero {b n : ℕ} (hb : 1 ≤ b) {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) : bSymbolDistCount b C 0 = C.card :=
  Finset.card_bij (fun p _ ↦ p.1) (fun _ hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun _ h1 _ h2 h ↦ Prod.ext h (((bSymbolDist_eq_zero_iff hb).mp
      (Finset.mem_filter.mp h1).2).symm.trans (h.trans ((bSymbolDist_eq_zero_iff hb).mp
      (Finset.mem_filter.mp h2).2))))
    (fun x hx ↦ ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩,
      bSymbolDist_self b x⟩, rfl⟩)
/-- Summing `bSymbolDistCount b C i` over `i ∈ range (n + 1)` gives `C.card ^ 2`. -/
theorem sum_bSymbolDistCount_eq_sq (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) :
    ∑ i ∈ Finset.range (n + 1), bSymbolDistCount b C i = C.card ^ 2 := by
  simp_rw [bSymbolDistCount_def]
  rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
    show (Finset.range (n + 1)).biUnion
      (fun i ↦ (C ×ˢ C).filter fun p ↦ bSymbolDist b p.1 p.2 = i) = C ×ˢ C from by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Nat.lt_succ_iff]
      exact ⟨by rintro ⟨-, -, hp, -⟩; exact hp,
        fun hp ↦ ⟨bSymbolDist b p.1 p.2, bSymbolDist_le b _ _, hp, rfl⟩⟩,
    Finset.card_product, sq]
/-- The $b$-symbol distance distribution `bSymbolDistCount b C i / C.card`. -/
noncomputable def bSymbolDistDist (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) (i : ℕ) : ℝ := (bSymbolDistCount b C i : ℝ) / C.card
/-- Definitional expansion of `TauCeti.bSymbolDistDist`. -/
theorem bSymbolDistDist_def (b : ℕ) {n : ℕ} {α : Type*} [DecidableEq α] (C : Finset (Fin n → α))
    (i : ℕ) : bSymbolDistDist b C i = (bSymbolDistCount b C i : ℝ) / C.card := rfl
/-- The number of words in `C : Set (Fin n → α)` of $b$-symbol weight `w`. -/
noncomputable def bSymbolWeightDistribution (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : Set (Fin n → α)) (w : ℕ) : ℕ :=
  Nat.card {x : Fin n → α // x ∈ C ∧ bSymbolWeight b x = w}
/-- Definitional expansion of `TauCeti.bSymbolWeightDistribution`. -/
theorem bSymbolWeightDistribution_def (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : Set (Fin n → α)) (w : ℕ) : bSymbolWeightDistribution b C w =
      Nat.card {x : Fin n → α // x ∈ C ∧ bSymbolWeight b x = w} := rfl
/-- The one-variable $b$-symbol weight polynomial `∑ w ∈ range (n + 1), A_w^b(C) X^w`. -/
noncomputable def bSymbolWeightPolynomial (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : Set (Fin n → α)) : Polynomial ℤ :=
  ∑ w ∈ Finset.range (n + 1), Polynomial.monomial w (bSymbolWeightDistribution b C w : ℤ)
/-- Definitional expansion of `TauCeti.bSymbolWeightPolynomial`. -/
theorem bSymbolWeightPolynomial_def (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : Set (Fin n → α)) : bSymbolWeightPolynomial b C =
      ∑ w ∈ Finset.range (n + 1), Polynomial.monomial w (bSymbolWeightDistribution b C w : ℤ) := rfl
/-- Coefficients of `bSymbolWeightPolynomial b C` recover `bSymbolWeightDistribution b C`. -/
@[simp]
theorem coeff_bSymbolWeightPolynomial (b : ℕ) {n : ℕ} {α : Type*} [Zero α] [DecidableEq α]
    (C : Set (Fin n → α)) (w : ℕ) :
    (bSymbolWeightPolynomial b C).coeff w = bSymbolWeightDistribution b C w := by
  rw [bSymbolWeightPolynomial_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]; rw [Finset.sum_ite_eq, ite_eq_left_iff]; intro hw
  simp [show bSymbolWeightDistribution b C w = 0 from by
    rw [bSymbolWeightDistribution_def, Nat.card_eq_zero]
    exact .inl ⟨fun x ↦ ((bSymbolWeight_le b x.val).trans_lt
      (by simpa [Nat.lt_succ_iff] using hw)).ne x.property.2⟩]
/-- **Distance-count bridge under simplex concatenation**. -/
theorem codeDistCount_image_bSymbolSimplexConcat {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b n : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))]
    (C : Finset (Fin n → F)) (i : ℕ) :
    codeDistCount (C.image (bSymbolSimplexConcat F b n)) (i * Fintype.card F ^ (b - 1)) =
      bSymbolDistCount b C i := by
  rw [codeDistCount_def, bSymbolDistCount_def]; symm
  have hinj := bSymbolSimplexConcat_injective (F := F) hb n
  have hpow : 0 < Fintype.card F ^ (b - 1) := pow_pos Fintype.card_pos _
  refine Finset.card_bij
    (fun p _ ↦ (bSymbolSimplexConcat F b n p.1, bSymbolSimplexConcat F b n p.2))
    (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Prod.ext (hinj (congrArg Prod.fst h))
      (hinj (congrArg Prod.snd h))) (fun q hq ↦ ?_)
  · obtain ⟨hpm, hpd⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h1,
      Finset.mem_image_of_mem _ h2⟩, by rw [hammingDist_bSymbolSimplexConcat, hpd, mul_comm]⟩
  · obtain ⟨hqm, hqd⟩ := Finset.mem_filter.mp hq; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqm
    rcases Finset.mem_image.mp h1 with ⟨x, hx, hxq⟩; rcases Finset.mem_image.mp h2 with ⟨y, hy, hyq⟩
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩, Prod.ext hxq hyq⟩
    rw [← hxq, ← hyq, hammingDist_bSymbolSimplexConcat, mul_comm (Fintype.card F ^ (b - 1))] at hqd
    exact Nat.eq_of_mul_eq_mul_right hpow hqd
/-- **Weight-polynomial identity under simplex concatenation**. -/
theorem weightPolynomial_image_bSymbolSimplexConcat {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {b n : ℕ} (hb : 1 ≤ b) [Fintype (Projectivization F (Fin b → F))]
    (C : Set (Fin n → F)) : Set.weightPolynomial (bSymbolSimplexConcat F b n '' C) =
      (bSymbolWeightPolynomial b C).comp (Polynomial.X ^ (Fintype.card F ^ (b - 1))) := by
  have hinj := bSymbolSimplexConcat_injective (F := F) hb n
  have hpow : 0 < Fintype.card F ^ (b - 1) := pow_pos Fintype.card_pos _
  ext k; rw [Set.coeff_weightPolynomial, bSymbolWeightPolynomial_def, Polynomial.sum_comp,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coeff_monomial_apply, mul_comm (Fintype.card F ^ (b - 1))]
  by_cases hk : ∃ w ∈ Finset.range (n + 1), w * Fintype.card F ^ (b - 1) = k
  · obtain ⟨w, hw, rfl⟩ := hk
    have huniq : ∀ x ∈ Finset.range (n + 1),
        (if w * Fintype.card F ^ (b - 1) = x * Fintype.card F ^ (b - 1) then
          (bSymbolWeightDistribution b C x : ℤ) else 0) =
          if x = w then (bSymbolWeightDistribution b C w : ℤ) else 0 := fun x _ ↦ by
      by_cases hxw : x = w
      · subst hxw; simp
      · simp [hxw, show w * Fintype.card F ^ (b - 1) ≠ x * Fintype.card F ^ (b - 1) from
          fun h ↦ hxw (Nat.eq_of_mul_eq_mul_right hpow h.symm)]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd hw h),
      Set.weightDistribution_def, bSymbolWeightDistribution_def]
    let f : {x // x ∈ C ∧ bSymbolWeight b x = w} → {y // y ∈ bSymbolSimplexConcat F b n '' C ∧
        hammingNorm y = w * Fintype.card F ^ (b - 1)} := fun x ↦
      ⟨bSymbolSimplexConcat F b n x.val, Set.mem_image_of_mem _ x.property.1,
        (hammingNorm_bSymbolSimplexConcat x.val).trans (by rw [x.property.2, mul_comm])⟩
    exact congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective f
      ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)), fun ⟨y, ⟨x, hx, hy⟩, hn⟩ ↦ by
        subst hy; rw [hammingNorm_bSymbolSimplexConcat, mul_comm (Fintype.card F ^ (b - 1))] at hn
        exact ⟨⟨x, hx, Nat.eq_of_mul_eq_mul_right hpow hn⟩, rfl⟩⟩)).symm
  · rw [Finset.sum_eq_zero fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd ⟨w, hw, h.symm⟩ hk]
    have hwd0 : (bSymbolSimplexConcat F b n '' C).weightDistribution k = 0 := by
      rw [Set.weightDistribution_def, Nat.card_eq_zero]
      refine .inl ⟨fun ⟨_, ⟨x, _, rfl⟩, hn⟩ ↦ hk ⟨bSymbolWeight b x,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (bSymbolWeight_le b x)), ?_⟩⟩
      rw [hammingNorm_bSymbolSimplexConcat, mul_comm] at hn; exact hn
    simp [hwd0]
private lemma pow_sub_one_le_geom_div {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) :
    q ^ (b - 1) ≤ (q ^ b - 1) / (q - 1) := by
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  have : q ^ (b - 1) * (q - 1) = q ^ b - q ^ (b - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ, Nat.sub_add_cancel hb]
  have : 1 ≤ q ^ (b - 1) := Nat.one_le_pow _ _ (by omega); omega
/-- **$b$-symbol Krawtchouk positivity (distance-count form)** for all `k : ℕ`. -/
theorem sum_bSymbolDistCount_mul_krawtchouk_nonneg {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {b n : ℕ} (hb : 1 ≤ b) (C : Finset (Fin n → F)) (k : ℕ) :
    (0 : ℤ) ≤ ∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℤ) *
      krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
        k (i * Fintype.card F ^ (b - 1)) := by
  classical
  let _ : Fintype (Projectivization F (Fin b → F)) := Fintype.ofFinite _
  let q := Fintype.card F; let N := ((q ^ b - 1) / (q - 1)) * n
  have hpos := sum_codeDistCount_mul_krawtchouk_nonneg (C.image (bSymbolSimplexConcat F b n)) k
  rw [card_bSymbolSimplexConcat_coords F b n] at hpos
  have hpow : 0 < q ^ (b - 1) := pow_pos Fintype.card_pos _
  have hcongr : ∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℤ) *
        krawtchouk q N k (i * q ^ (b - 1)) = ∑ i ∈ Finset.range (n + 1),
      (codeDistCount (C.image (bSymbolSimplexConcat F b n)) (i * q ^ (b - 1)) : ℤ) *
        krawtchouk q N k (i * q ^ (b - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [codeDistCount_image_bSymbolSimplexConcat hb C i]
  rw [hcongr, ← Finset.sum_image (f := fun j ↦
      (codeDistCount (C.image (bSymbolSimplexConcat F b n)) j : ℤ) * krawtchouk q N k j)
    (fun i₁ _ i₂ _ h ↦ Nat.eq_of_mul_eq_mul_right hpow h)]
  have hsub : (Finset.range (n + 1)).image (fun i ↦ i * q ^ (b - 1)) ⊆ Finset.range (N + 1) := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      rw [show N = n * ((q ^ b - 1) / (q - 1)) from mul_comm _ n]
      exact Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        (pow_sub_one_le_geom_div Fintype.one_lt_card hb)))
  refine hpos.trans_eq (Finset.sum_subset hsub fun j _ hj_not ↦ ?_).symm
  have h0 : codeDistCount (C.image (bSymbolSimplexConcat F b n)) j = 0 := by
    rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨u, v⟩ huv hd; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    rcases Finset.mem_image.mp hu with ⟨x, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, -, rfl⟩; rw [hammingDist_bSymbolSimplexConcat] at hd
    exact hj_not (Finset.mem_image.mpr ⟨bSymbolDist b x y, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (bSymbolDist_le b x y)), by rw [← hd, mul_comm]⟩)
  simp [h0]
/-- **$b$-symbol Krawtchouk positivity (distance-distribution form)** for all `k : ℕ`. -/
theorem sum_bSymbolDistDist_mul_krawtchouk_nonneg {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {b n : ℕ} (hb : 1 ≤ b) (C : Finset (Fin n → F)) (k : ℕ) :
    (0 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i *
      (krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
        k (i * Fintype.card F ^ (b - 1)) : ℝ) := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp [bSymbolDistDist_def, h0]
  · have hC : (0 : ℝ) < C.card := by exact_mod_cast hpos
    rw [show ∑ i ∈ Finset.range (n + 1), bSymbolDistDist b C i *
          (krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
            k (i * Fintype.card F ^ (b - 1)) : ℝ) =
        (C.card : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℝ) *
          (krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
            k (i * Fintype.card F ^ (b - 1)) : ℝ) from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        simp [bSymbolDistDist_def, div_eq_inv_mul, mul_assoc]]
    exact mul_nonneg (inv_nonneg.mpr hC.le)
      (by exact_mod_cast sum_bSymbolDistCount_mul_krawtchouk_nonneg hb C k)
/-- Feasibility predicate for the $b$-symbol Delsarte linear program. -/
def IsBSymbolLPFeasible (b q n d : ℕ) (B : Fin (n + 1) → ℝ) : Prop :=
  B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧ (∀ i : Fin (n + 1), 0 ≤ B i) ∧
    (∀ k ∈ Finset.range (((q ^ b - 1) / (q - 1)) * n + 1), 0 ≤ ∑ i : Fin (n + 1), B i *
      (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k (i.val * q ^ (b - 1)) : ℝ))
/-- Definitional expansion of `TauCeti.IsBSymbolLPFeasible`. -/
theorem isBSymbolLPFeasible_def (b q n d : ℕ) (B : Fin (n + 1) → ℝ) :
    IsBSymbolLPFeasible b q n d B =
      (B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧ (∀ k ∈ Finset.range (((q ^ b - 1) / (q - 1)) * n + 1),
          0 ≤ ∑ i : Fin (n + 1), B i *
            (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k (i.val * q ^ (b - 1)) : ℝ))) := rfl
/-- Equivalence characterization of `TauCeti.IsBSymbolLPFeasible`. -/
@[simp, grind =]
theorem isBSymbolLPFeasible_iff {b q n d : ℕ} {B : Fin (n + 1) → ℝ} :
    IsBSymbolLPFeasible b q n d B ↔
      B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧ (∀ k ∈ Finset.range (((q ^ b - 1) / (q - 1)) * n + 1),
          0 ≤ ∑ i : Fin (n + 1), B i *
            (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k (i.val * q ^ (b - 1)) : ℝ)) := Iff.rfl
/-- Every feasible vector for `IsBSymbolLPFeasible` (`1 ≤ b`, `2 ≤ q`) has sum at most `q ^ N`. -/
theorem sum_le_pow_of_isBSymbolLPFeasible {b q n d : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q)
    {B : Fin (n + 1) → ℝ} (hB : IsBSymbolLPFeasible b q n d B) :
    ∑ i : Fin (n + 1), B i ≤ (q : ℝ) ^ (((q ^ b - 1) / (q - 1)) * n) := by
  let N := ((q ^ b - 1) / (q - 1)) * n; obtain ⟨h0, -, -, hdual⟩ := isBSymbolLPFeasible_iff.mp hB
  have hqpow : 0 < q ^ (b - 1) := pow_pos (by omega) _; have hgeom := pow_sub_one_le_geom_div hq hb
  calc ∑ i : Fin (n + 1), B i
      = ∑ i : Fin (n + 1), B i * (krawtchouk q N 0 (i.val * q ^ (b - 1)) : ℝ) := by
        simp [krawtchouk_zero]
    _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ i : Fin (n + 1),
          B i * (krawtchouk q N k (i.val * q ^ (b - 1)) : ℝ) :=
        Finset.single_le_sum hdual (Finset.mem_range.mpr (Nat.zero_lt_succ N))
    _ = ∑ i : Fin (n + 1), B i * ∑ k ∈ Finset.range (N + 1),
          (krawtchouk q N k (i.val * q ^ (b - 1)) : ℝ) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    _ = ∑ i : Fin (n + 1), B i * (if i.val * q ^ (b - 1) = 0 then (q : ℝ) ^ N else 0) :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (B i * ·) (by
          exact_mod_cast sum_krawtchouk_eq_pow_ite q N (by
            rw [show N = n * ((q ^ b - 1) / (q - 1)) from mul_comm _ n]
            exact Nat.mul_le_mul (Nat.lt_succ_iff.mp i.isLt) hgeom))
    _ = (q : ℝ) ^ N := by
        simp_rw [show ∀ i : Fin (n + 1),
            B i * (if i.val * q ^ (b - 1) = 0 then (q : ℝ) ^ N else 0) =
            if i = 0 then (q : ℝ) ^ N else 0 from fun i ↦
          if hi : i = 0 then (by subst hi; simp [h0])
          else (by simp [hi, mul_ne_zero (Fin.val_ne_zero_iff.mpr hi) hqpow.ne'])]
        simp
/-- Compactness attainment of the $b$-symbol LP maximum whenever `1 ≤ b` and `2 ≤ q`. -/
theorem exists_isGreatest_bSymbolLPObjective {b q : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q) (n d : ℕ) :
    ∃ B : Fin (n + 1) → ℝ, IsBSymbolLPFeasible b q n d B ∧
      IsGreatest ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) ''
        {B' | IsBSymbolLPFeasible b q n d B'}) (∑ i, B i) := by
  let N := ((q ^ b - 1) / (q - 1)) * n
  let S : Set (Fin (n + 1) → ℝ) := {B | IsBSymbolLPFeasible b q n d B}
  have hS_closed : IsClosed S := by
    rw [show S = {B : Fin (n + 1) → ℝ | B 0 = 1} ∩
        {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0} ∩
        {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ B i} ∩
        {B : Fin (n + 1) → ℝ | ∀ k ∈ Finset.range (N + 1),
          0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q N k (i.val * q ^ (b - 1)) : ℝ)} from by
      ext B; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, isBSymbolLPFeasible_iff]; tauto]
    simp only [Set.ofPred_forall]
    refine (((isClosed_singleton.preimage (continuous_apply 0)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage (continuous_apply i))).inter
      (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i))).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_Ici.preimage (by fun_prop : Continuous fun B : Fin (n + 1) → ℝ ↦
          ∑ i : Fin (n + 1), B i * (krawtchouk q N k (i.val * q ^ (b - 1)) : ℝ)))
  obtain ⟨B, hBS, hBmax⟩ := ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed
    fun B hB i _ ↦ ⟨hB.2.2.1 i, (Finset.single_le_sum (fun j _ ↦ hB.2.2.1 j)
      (Finset.mem_univ i)).trans (sum_le_pow_of_isBSymbolLPFeasible hb hq hB)⟩).exists_isMaxOn
    ⟨fun i ↦ if i = 0 then (1 : ℝ) else 0, by
      rw [Set.mem_ofPred_eq]
      refine ⟨by simp, fun i hi _ ↦ by simp [show i ≠ 0 from fun h ↦ by simp [h] at hi],
        fun i ↦ by dsimp; split_ifs <;> norm_num, fun k _ ↦ ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Fin.val_zero, zero_mul]
      rw [krawtchouk_def, Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one,
          Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        have : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ q))
        positivity
      · intro a _ ha0; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]; simp
      · intro hm; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hm⟩
    (by fun_prop : Continuous fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i).continuousOn
  exact ⟨B, hBS, ⟨B, hBS, rfl⟩, by rintro _ ⟨B', hB', rfl⟩; exact hBmax hB'⟩
/-- The $b$-symbol linear programming upper bound $\mathrm{LP}_q^{(b)}(n, d)$. -/
noncomputable def bSymbolLPBound (b q n d : ℕ) : ℝ :=
  sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) '' {B | IsBSymbolLPFeasible b q n d B})
/-- Definitional expansion of `TauCeti.bSymbolLPBound`. -/
theorem bSymbolLPBound_def (b q n d : ℕ) : bSymbolLPBound b q n d =
    sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) '' {B | IsBSymbolLPFeasible b q n d B}) := rfl
/-- Every feasible vector for `IsBSymbolLPFeasible` (`1 ≤ b`, `2 ≤ q`) has sum at most
`bSymbolLPBound b q n d`. -/
theorem le_bSymbolLPBound_of_isBSymbolLPFeasible {b q n d : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q)
    {B : Fin (n + 1) → ℝ} (hB : IsBSymbolLPFeasible b q n d B) :
    ∑ i : Fin (n + 1), B i ≤ bSymbolLPBound b q n d := by
  rw [bSymbolLPBound_def]
  refine le_csSup ⟨(q : ℝ) ^ (((q ^ b - 1) / (q - 1)) * n), ?_⟩ ⟨B, hB, rfl⟩
  rintro _ ⟨B', hB', rfl⟩; exact sum_le_pow_of_isBSymbolLPFeasible hb hq hB'
/-- When `1 ≤ b` and `2 ≤ q`, `bSymbolLPBound b q n d` is attained by a feasible vector `B`. -/
theorem exists_sum_eq_bSymbolLPBound {b q : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q) (n d : ℕ) :
    ∃ B : Fin (n + 1) → ℝ, IsBSymbolLPFeasible b q n d B ∧ ∑ i, B i = bSymbolLPBound b q n d := by
  obtain ⟨B, hB, hmax⟩ := exists_isGreatest_bSymbolLPObjective hb hq n d
  exact ⟨B, hB, hmax.csSup_eq.symm⟩
/-- Ambient-space upper bound `bSymbolLPBound b q n d ≤ q ^ (((q ^ b - 1) / (q - 1)) * n)`. -/
theorem bSymbolLPBound_le_pow {b q : ℕ} (hb : 1 ≤ b) (hq : 2 ≤ q) (n d : ℕ) :
    bSymbolLPBound b q n d ≤ (q : ℝ) ^ (((q ^ b - 1) / (q - 1)) * n) := by
  obtain ⟨B, hB, hsum⟩ := exists_sum_eq_bSymbolLPBound hb hq n d
  exact hsum ▸ sum_le_pow_of_isBSymbolLPFeasible hb hq hB
/-- At `b = 1` and `2 ≤ q`, `IsBSymbolLPFeasible 1 q n d B ↔ IsHammingLPFeasible q n d B`. -/
theorem isBSymbolLPFeasible_one_iff {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) (B : Fin (n + 1) → ℝ) :
    IsBSymbolLPFeasible 1 q n d B ↔ IsHammingLPFeasible q n d B := by
  have hdiv : (q ^ 1 - 1) / (q - 1) = 1 := by simp [Nat.div_self (by omega : 0 < q - 1)]
  rw [isBSymbolLPFeasible_iff, isHammingLPFeasible_iff, hdiv, one_mul]
  simp only [Nat.sub_self, pow_zero, mul_one]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h k ↦ h k.val (Finset.mem_range.mpr k.isLt),
    fun h k hk ↦ h ⟨k, Finset.mem_range.mp hk⟩⟩
/-- At `b = 1` and `2 ≤ q`, `bSymbolLPBound 1 q n d = hammingLPBound q n d`. -/
theorem bSymbolLPBound_one_eq_hammingLPBound {q : ℕ} (hq : 2 ≤ q) (n d : ℕ) :
    bSymbolLPBound 1 q n d = hammingLPBound q n d := by
  rw [bSymbolLPBound_def, hammingLPBound_def]; congr 2; ext B
  exact isBSymbolLPFeasible_one_iff hq n d B
private lemma exists_bSymbolDistDist_isBSymbolLPFeasible_of_field (F : Type*) [Field F] [Fintype F]
    {b : ℕ} (hb : 1 ≤ b) (n d : ℕ) :
    ∃ B : Fin (n + 1) → ℝ, IsBSymbolLPFeasible b (Fintype.card F) n d B ∧
      ∑ i, B i = (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) := by
  classical
  obtain ⟨C₀, hne₀, hsep₀, hcard₀⟩ :=
    exists_bSymbolCode_card_eq_maxBSymbolCodeCard b (Fintype.card_pos (α := F)) n d
  let Φ : (Fin n → Fin (Fintype.card F)) ≃ (Fin n → F) :=
    Equiv.piCongrRight fun _ ↦ (Fintype.equivFin F).symm
  let C : Finset (Fin n → F) := C₀.image Φ; have hne : C.Nonempty := hne₀.image Φ
  have hC_pos : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr hne
  let B : Fin (n + 1) → ℝ := fun i ↦ bSymbolDistDist b C i.val
  have hsum : ∑ i : Fin (n + 1), B i = (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) := by
    have hsq : ∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℝ) = (C.card : ℝ) ^ 2 := by
      exact_mod_cast sum_bSymbolDistCount_eq_sq b C
    calc ∑ i : Fin (n + 1), bSymbolDistDist b C i.val
        = (∑ i ∈ Finset.range (n + 1), (bSymbolDistCount b C i : ℝ)) / C.card := by
          rw [Fin.sum_univ_eq_sum_range (fun i ↦ bSymbolDistDist b C i) (n + 1)]
          simp_rw [bSymbolDistDist_def, Finset.sum_div]
      _ = maxBSymbolCodeCard b (Fintype.card F) n d := by
          rw [hsq, show (C.card : ℝ) ^ 2 / C.card = C.card by field_simp,
            Finset.card_image_of_injective C₀ Φ.injective, hcard₀]
  refine ⟨B, ⟨by simp [B, bSymbolDistDist_def, bSymbolDistCount_zero hb C, div_self hC_pos.ne'],
    fun i hi1 hid ↦ ?_, fun i ↦ by dsimp [B, bSymbolDistDist]; positivity, fun k _ ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ bSymbolDistDist b C i *
        (krawtchouk (Fintype.card F) (((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n)
          k (i * Fintype.card F ^ (b - 1)) : ℝ)) (n + 1)]
      exact sum_bSymbolDistDist_mul_krawtchouk_nonneg hb C k⟩, hsum⟩
  · have h0 : bSymbolDistCount b C i.val = 0 := by
      rw [bSymbolDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hxy hdist; rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩; rw [bSymbolDist_piCongrRight] at hdist
      have hne_xy : x₀ ≠ y₀ := fun heq ↦ by rw [heq, bSymbolDist_self] at hdist; omega
      have := hsep₀ x₀ hx₀ y₀ hy₀ hne_xy; change bSymbolDist b x₀ y₀ = i.val at hdist; omega
    simp [B, bSymbolDistDist_def, h0]
/-- **Delsarte $b$-Symbol Linear Programming Bound** over any finite field `F`. -/
theorem maxBSymbolCodeCard_le_bSymbolLPBound_of_field (F : Type*) [Field F] [Fintype F]
    {b : ℕ} (hb : 1 ≤ b) (n d : ℕ) :
    (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) ≤ bSymbolLPBound b (Fintype.card F) n d := by
  obtain ⟨B, hB, hsum⟩ := exists_bSymbolDistDist_isBSymbolLPFeasible_of_field F hb n d
  exact hsum ▸ le_bSymbolLPBound_of_isBSymbolLPFeasible hb Fintype.one_lt_card hB
/-- **Delsarte $b$-Symbol Linear Programming Bound** for every prime power `q`. -/
theorem maxBSymbolCodeCard_le_bSymbolLPBound {b q : ℕ} (hb : 1 ≤ b) (hq : IsPrimePow q)
    (n d : ℕ) : (maxBSymbolCodeCard b q n d : ℝ) ≤ bSymbolLPBound b q n d := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩; let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  simpa only [hcard] using maxBSymbolCodeCard_le_bSymbolLPBound_of_field F hb n d
/-- Truncated (`0 ≤ k ≤ n`) $b$-symbol linear programming feasibility predicate. -/
def IsBSymbolLPTruncatedFeasible (b q n d : ℕ) (B : Fin (n + 1) → ℝ) : Prop :=
  B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧ (∀ i : Fin (n + 1), 0 ≤ B i) ∧
    (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i *
      (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k.val (i.val * q ^ (b - 1)) : ℝ))
/-- Definitional expansion of `TauCeti.IsBSymbolLPTruncatedFeasible`. -/
theorem isBSymbolLPTruncatedFeasible_def (b q n d : ℕ) (B : Fin (n + 1) → ℝ) :
    IsBSymbolLPTruncatedFeasible b q n d B =
      (B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧ (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i *
          (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k.val (i.val * q ^ (b - 1)) : ℝ))) := rfl
/-- Equivalence characterization of `TauCeti.IsBSymbolLPTruncatedFeasible`. -/
@[simp, grind =]
theorem isBSymbolLPTruncatedFeasible_iff {b q n d : ℕ} {B : Fin (n + 1) → ℝ} :
    IsBSymbolLPTruncatedFeasible b q n d B ↔
      B 0 = 1 ∧ (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧ (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i *
          (krawtchouk q (((q ^ b - 1) / (q - 1)) * n) k.val (i.val * q ^ (b - 1)) : ℝ)) := Iff.rfl
/-- **Truncated $b$-Symbol Linear Programming Bound** over any finite field `F`. -/
theorem maxBSymbolCodeCard_le_bSymbolLPTruncatedBound_of_field (F : Type*) [Field F] [Fintype F]
    {b : ℕ} (hb : 1 ≤ b) (n d : ℕ) (hbdd : BddAbove ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
      {B | IsBSymbolLPTruncatedFeasible b (Fintype.card F) n d B})) :
    (maxBSymbolCodeCard b (Fintype.card F) n d : ℝ) ≤
      sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
        {B | IsBSymbolLPTruncatedFeasible b (Fintype.card F) n d B}) := by
  obtain ⟨B, hB, hsum⟩ := exists_bSymbolDistDist_isBSymbolLPFeasible_of_field F hb n d
  have hn_le : n ≤ ((Fintype.card F ^ b - 1) / (Fintype.card F - 1)) * n :=
    Nat.le_mul_of_pos_left n ((Nat.one_le_pow (b - 1) (Fintype.card F) Fintype.card_pos).trans
      (pow_sub_one_le_geom_div Fintype.one_lt_card hb))
  exact hsum ▸ le_csSup hbdd ⟨B, ⟨hB.1, hB.2.1, hB.2.2.1, fun k ↦ hB.2.2.2 k.val
    (Finset.mem_range.mpr (by have := k.isLt; omega))⟩, rfl⟩
/-- **Truncated $b$-Symbol Linear Programming Bound** for any prime power `q`. -/
theorem maxBSymbolCodeCard_le_bSymbolLPTruncatedBound {b q : ℕ} (hb : 1 ≤ b) (hq : IsPrimePow q)
    (n d : ℕ) (hbdd : BddAbove ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
      {B | IsBSymbolLPTruncatedFeasible b q n d B})) :
    (maxBSymbolCodeCard b q n d : ℝ) ≤
      sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) ''
        {B | IsBSymbolLPTruncatedFeasible b q n d B}) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩; let F := GaloisField p k; let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  simpa only [hcard] using
    maxBSymbolCodeCard_le_bSymbolLPTruncatedBound_of_field F hb n d (by simpa [hcard] using hbdd)
end SimplexConcatAndLP
/-! ### 5. Concrete `[Nontrivial]` Witnesses -/
section ConcreteWitnesses
/-- **Extension-embedding witness**: over `F = ZMod 2` with `b = 2`, `{0, ![1, 0, 1, 0]}` embeds
isometrically into a degree-`2` field extension `E` of cardinality `4`. -/
theorem bSymbolExtensionEmbed_witness_fin_four_zmod_two :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (_ : Fintype E) (_ : DecidableEq E)
      (γ : E), Fintype.card E = 4 ∧
      hammingNorm (bSymbolExtensionEmbed 2 4 γ (![1, 0, 1, 0] : Fin 4 → ZMod 2)) = 4 ∧
      ({0, (![1, 0, 1, 0] : Fin 4 → ZMod 2)} : Finset (Fin 4 → ZMod 2)).card ≤
        maxHammingCodeCard 4 4 4 := by
  let y : Fin 4 → ZMod 2 := ![1, 0, 1, 0]; let C : Finset (Fin 4 → ZMod 2) := {0, y}
  obtain ⟨E, hF, hAlg, hFin, hDec, γ, hcardE, -, hnorm, -, -⟩ :=
    exists_hammingCode_image_of_field (F := ZMod 2) (by decide : 1 ≤ 2) C
  have hle := card_le_maxHammingCodeCard_pow_of_field (b := 2) (d := 4) (by decide) (C := C)
    (fun u hu v hv huv ↦ by
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd rfl huv
      · rw [bSymbolDist_zero_left]; exact bSymbolWeight_fin_four_zmod_two.1.ge
      · rw [bSymbolDist_zero_right]; exact bSymbolWeight_fin_four_zmod_two.1.ge
      · exact absurd rfl huv)
  rw [ZMod.card] at hcardE hle
  exact ⟨E, hF, hAlg, hFin, hDec, γ, hcardE.trans (by norm_num),
    hnorm y (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y))),
    hle.trans_eq (by norm_num)⟩
/-- **Four-block & recurrence witness**: explicit cross-window evaluation and
`maxBSymbolCodeCard 3 2 11 10 ≤ 2 * maxBSymbolCodeCard 3 2 10 8`. -/
theorem bSymbol_recurrence_witness_three_two :
    bSymbolCrossWindowWeight (b := 3) (![1, 0] : Fin 2 → Fin 2) (![0, 1] : Fin 2 → Fin 2) = 2 ∧
      maxBSymbolCodeCard 3 2 11 10 ≤ 2 * maxBSymbolCodeCard 3 2 10 8 := by
  refine ⟨?_, ?_⟩
  · rw [bSymbolCrossWindowWeight_def]
    have hu : (Finset.univ.filter fun t : Fin (3 - 1) ↦
        (∃ i : Fin (3 - 1), t.val ≤ i.val ∧ (![1, 0] : Fin 2 → Fin 2) i ≠ 0) ∨
        (∃ j : Fin (3 - 1), j.val ≤ t.val ∧ (![0, 1] : Fin 2 → Fin 2) j ≠ 0)) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun t ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases t
      · exact Or.inl ⟨0, by simp, by simp⟩
      · exact Or.inr ⟨1, by simp, by simp⟩
    rw [hu, Finset.card_univ, Fintype.card_fin]
  · have h := maxBSymbolCodeCard_recurrence_mul_le (b := 3) (q := 2) (n := 11) (d := 10)
      (m := 1) (r := 0) (by omega) (by omega) (by omega) (by omega)
    have hv := bSymbolBallVolume_zero_right (b := 3) (q := 2) (by omega) (by omega) 1
    have hstep : ∀ {n' d' v : ℕ},
        maxBSymbolCodeCard 3 2 11 10 * v ≤ 2 ^ 1 * maxBSymbolCodeCard 3 2 n' d' →
        v = 1 → n' = 10 → d' = 8 →
        maxBSymbolCodeCard 3 2 11 10 ≤ 2 * maxBSymbolCodeCard 3 2 10 8 := by
      rintro _ _ _ hab rfl rfl rfl
      have hmul : ∀ a b : ℕ, a * 1 ≤ 2 ^ 1 * b → a ≤ 2 * b := fun a b h' ↦ by simpa using h'
      exact hmul _ _ hab
    exact hstep h hv (by omega) (by omega)
/-- **Sharp Plotkin witness**: `maxBSymbolCodeCard 3 2 7 7 = 8`. -/
theorem maxBSymbolCodeCard_plotkin_witness_three_two_seven : maxBSymbolCodeCard 3 2 7 7 = 8 := by
  have hub := (maxBSymbolCodeCard_plotkin_floor_le (b := 3) (q := 2) (n := 7) (d := 7)
    (by omega) (by omega) (by norm_num)).trans_eq
    (Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩ :
      Nat.floor ((7 : ℝ) / (7 - (1 - (2 : ℝ) ^ (-(3 : ℤ))) * 7)) = 8)
  let w : Fin 8 → Fin 7 → Fin 2 :=
    ![![1, 1, 1, 1, 1, 1, 1], ![0, 1, 0, 0, 0, 1, 1], ![1, 0, 1, 0, 0, 0, 1],
      ![1, 1, 0, 1, 0, 0, 0], ![0, 1, 1, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 1, 0],
      ![1, 0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 1, 0, 1]]
  have hinj : Function.Injective w := by decide
  have hsep : ∀ i j : Fin 8, i ≠ j → 7 ≤ bSymbolDist 3 (w i) (w j) := by decide
  have hlb := (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] :
    (Finset.univ.image w).card = 8) ▸ card_le_maxBSymbolCodeCard (Fintype.card_fin 2)
      (fun x hx y hy hxy ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨j, -, rfl⟩; exact hsep i j (fun h ↦ hxy (congrArg w h)))
  omega
/-- **True Gilbert–Varshamov witness & naive-extension-GV counterexample**. -/
theorem bSymbol_gilbert_witnesses :
    4 ≤ maxBSymbolCodeCard 2 2 4 3 ∧ (maxBSymbolCodeCard 3 2 5 3 : ℝ) ≤ 32 ∧
      (32 : ℝ) < (2 ^ (3 * 5) : ℝ) / (hammingBallVolume (2 ^ 3) 5 2 : ℝ) := by
  have hgv := pow_le_maxBSymbolCodeCard_mul_bSymbolBallVolume 2 (by omega : 1 ≤ 2) 4
    (by omega : 1 ≤ 3)
  rw [show 3 - 1 = 2 from rfl, bSymbolBallVolume_two_two_four_two] at hgv
  have h32 : maxBSymbolCodeCard 3 2 5 3 ≤ 32 := by
    obtain ⟨C, -, -, hcard⟩ :=
      exists_bSymbolCode_card_eq_maxBSymbolCodeCard 3 (by omega : 1 ≤ 2) 5 3
    have hle := Finset.card_le_univ C
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at hle; omega
  have hvol : hammingBallVolume (2 ^ 3) 5 2 = 526 := by rw [hammingBallVolume_def]; decide
  refine ⟨by omega, by exact_mod_cast h32, ?_⟩; rw [hvol]; norm_num
/-- **Positive $b$-symbol LP witness**: `bSymbolLPBound 2 2 11 10 ≤ 40 / 7` and
`maxBSymbolCodeCard 2 2 11 10 ≤ 5`. -/
theorem bSymbolLPBound_witness_two_two_eleven_ten :
    bSymbolLPBound 2 2 11 10 ≤ 40 / 7 ∧ maxBSymbolCodeCard 2 2 11 10 ≤ 5 := by
  have hub : bSymbolLPBound 2 2 11 10 ≤ 40 / 7 := by
    obtain ⟨B, hB, hsum⟩ :=
      exists_sum_eq_bSymbolLPBound (by omega : 1 ≤ 2) (by omega : 2 ≤ 2) 11 10
    obtain ⟨h0, hzero, hnn, hdual⟩ := isBSymbolLPFeasible_iff.mp hB
    have hk1 := hdual 1 (by decide)
    have hz : ∀ i : Fin 12, i ∉ ({0, 10, 11} : Finset (Fin 12)) → B i = 0 := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hi.1))
        (by fin_cases i <;> simp_all)
    have hsum_B : ∑ i : Fin 12, B i = 1 + B 10 + B 11 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 10, 11} : Finset (Fin 12)))
        (fun i _ hi ↦ hz i hi), Finset.sum_insert (by decide), Finset.sum_pair (by decide), h0]
      ring
    have hk1_eq : ∑ i : Fin 12, B i * (krawtchouk 2 (((2 ^ 2 - 1) / (2 - 1)) * 11) 1
        (i.val * 2 ^ (2 - 1)) : ℝ) = 33 - 7 * B 10 - 11 * B 11 := by
      rw [show ((2 ^ 2 - 1) / (2 - 1)) * 11 = 33 from by decide, ← Finset.sum_subset
          (Finset.subset_univ ({0, 10, 11} : Finset (Fin 12))) (fun i _ hi ↦ by simp [hz i hi]),
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), h0, Fin.val_zero, zero_mul,
        show krawtchouk 2 33 1 0 = 33 from by rw [krawtchouk_def]; decide,
        show (10 : Fin 12).val * 2 ^ (2 - 1) = 20 from by decide,
        show (11 : Fin 12).val * 2 ^ (2 - 1) = 22 from by decide,
        show krawtchouk 2 33 1 20 = -7 from by rw [krawtchouk_def]; decide,
        show krawtchouk 2 33 1 22 = -11 from by rw [krawtchouk_def]; decide]; norm_num; ring
    have := hnn 11; rw [← hsum, hsum_B]; linarith
  have hlp := (maxBSymbolCodeCard_le_bSymbolLPBound (by omega : 1 ≤ 2)
    (Nat.Prime.isPrimePow Nat.prime_two) 11 10).trans hub
  have hnat : maxBSymbolCodeCard 2 2 11 10 < 6 := by
    exact_mod_cast (show (maxBSymbolCodeCard 2 2 11 10 : ℝ) < 6 by linarith)
  exact ⟨hub, by omega⟩
/-- **Negative $b$-symbol LP witness**: setting `B 0 = 1`, `B 10 = 5`, and `0` elsewhere
violates `IsBSymbolLPFeasible 2 2 11 10` at `k = 1`. -/
theorem not_isBSymbolLPFeasible_witness_two_two_eleven_ten :
    ¬ IsBSymbolLPFeasible 2 2 11 10
      (fun i : Fin 12 ↦ if i.val = 0 then (1 : ℝ) else if i.val = 10 then 5 else 0) := by
  intro h; have hk1 := (isBSymbolLPFeasible_iff.mp h).2.2.2 1 (by decide)
  rw [show ((2 ^ 2 - 1) / (2 - 1)) * 11 = 33 from by decide,
    ← (Finset.sum_subset (Finset.subset_univ ({0, 10} : Finset (Fin 12))) fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [Fin.val_ne_zero_iff.mpr hi.1, show i.val ≠ 10 from fun heq ↦ hi.2 (Fin.ext heq)]),
    Finset.sum_pair (by decide), show (0 : Fin 12).val * 2 ^ (2 - 1) = 0 from by decide,
    show (10 : Fin 12).val * 2 ^ (2 - 1) = 20 from by decide,
    show krawtchouk 2 33 1 0 = 33 from by rw [krawtchouk_def]; decide,
    show krawtchouk 2 33 1 20 = -7 from by rw [krawtchouk_def]; decide] at hk1
  norm_num at hk1
end ConcreteWitnesses
end TauCeti
