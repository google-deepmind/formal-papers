module

public import PaperLib.Computability.EffectiveAlgebra.Conjugacy
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveAmalgProd
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveHNN
public import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.EffectiveMem
public import Mathlib.GroupTheory.Subgroup.Center

import PaperLib.Computability.EffectiveAlgebra.Basic
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.RE
import TauCeti.GroupTheory.HNNExtension.Basic
import TauCeti.GroupTheory.HNNExtension.Centralizer
import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.GroupTheory.HNNExtension.Double
import TauCeti.GroupTheory.HNNExtension.FreeFactor
import TauCeti.GroupTheory.HNNExtension.Map
import TauCeti.GroupTheory.HNNExtension.Torsion

/-!
# Triple Central Products, Reflexive HNN Double Copies, and Free-Product Centers

Provides three reusable algebraic and computability ingredients for center-preserving finitely
presented group embeddings:
1. `TripleCentralProduct` (`centralTripleKer`, `tripleEmb₁`, `tripleEmb₂`, `tripleEmb₃`,
   pairwise factor commutation `tripleEmb₁_mul_tripleEmb₂_comm`,
   `tripleEmb₁_mul_tripleEmb₃_comm`, `tripleEmb₂_mul_tripleEmb₃_comm`,
   `tripleEmb_eq_of_mem_center`, `center_tripleCentralProduct`,
   `mk_mem_tripleEmb₁_range_iff`, `mk_mem_tripleEmb₂_range_iff`,
   `mk_mem_tripleEmb₃_range_iff`, `hasSolvableWordProblem_tripleCentralProduct`, and
   `hasDecidableMem_tripleEmb₁_range` / `hasDecidableMem_tripleEmb₂_range` /
   `hasDecidableMem_tripleEmb₃_range`).
2. Reflexive HNN double-copy subgroup (`exists_doubleCopy_hom`, `hasDecidableMem_doubleCopy`).
3. Trivial center of nontrivial free products (`center_coprod_eq_bot`).
-/

public section

open scoped Monoid.Coprod Pointwise
universe u v w

namespace PaperLib.ClaphamEmbedding

/-! ### 1. Triple Central Product -/

section TripleCentralProduct

variable (G : Type u) [Group G]

/-- Central amalgamating kernel in `G × G × G`: central triples with `z₁ * z₂ * z₃ = 1`. -/
def centralTripleKer : Subgroup (G × G × G) where
  carrier := {p | p.1 ∈ Subgroup.center G ∧ p.2.1 ∈ Subgroup.center G ∧
    p.2.2 ∈ Subgroup.center G ∧ p.1 * p.2.1 * p.2.2 = 1}
  one_mem' := ⟨one_mem _, one_mem _, one_mem _, by simp⟩
  mul_mem' {p q} hp hq := by
    refine ⟨mul_mem hp.1 hq.1, mul_mem hp.2.1 hq.2.1, mul_mem hp.2.2.1 hq.2.2.1, ?_⟩
    have h1 := Subgroup.mem_center_iff.mp hq.1 p.2.1
    have h2 := Subgroup.mem_center_iff.mp hq.1 p.2.2
    have h3 := Subgroup.mem_center_iff.mp hq.2.1 p.2.2
    calc (p.1 * q.1) * (p.2.1 * q.2.1) * (p.2.2 * q.2.2)
        = p.1 * (q.1 * p.2.1) * (q.2.1 * p.2.2) * q.2.2 := by simp [mul_assoc]
      _ = (p.1 * p.2.1 * p.2.2) * (q.1 * q.2.1 * q.2.2) := by
          rw [← h1, ← h3]; simp only [mul_assoc]; rw [← mul_assoc q.1, ← h2]; simp [mul_assoc]
      _ = 1 := by rw [hp.2.2.2, hq.2.2.2, mul_one]
  inv_mem' {p} hp := by
    refine ⟨inv_mem hp.1, inv_mem hp.2.1, inv_mem hp.2.2.1, ?_⟩
    have h1 := Subgroup.mem_center_iff.mp (inv_mem hp.1) p.2.1⁻¹
    have h2 := Subgroup.mem_center_iff.mp (inv_mem hp.1) p.2.2⁻¹
    have h3 := Subgroup.mem_center_iff.mp (inv_mem hp.2.1) p.2.2⁻¹
    simp only [Prod.fst_inv, Prod.snd_inv]
    rw [show p.1⁻¹ * p.2.1⁻¹ * p.2.2⁻¹ = (p.1 * p.2.1 * p.2.2)⁻¹ by
      rw [mul_assoc, ← h3, ← mul_assoc, ← h2, mul_assoc, ← h1, ← mul_assoc]
      simp [mul_inv_rev, mul_assoc], hp.2.2.2, inv_one]

/-- Definitional carrier characterization of `ClaphamEmbedding.centralTripleKer`. -/
theorem centralTripleKer_def : (centralTripleKer G : Set (G × G × G)) =
    {p | p.1 ∈ Subgroup.center G ∧ p.2.1 ∈ Subgroup.center G ∧
      p.2.2 ∈ Subgroup.center G ∧ p.1 * p.2.1 * p.2.2 = 1} := by rfl

/-- `centralTripleKer G` is normal in `G × G × G`. -/
instance instNormalCentralTripleKer : (centralTripleKer G).Normal where
  conj_mem n hn g := by
    have h : g * n * g⁻¹ = n := Prod.ext
      (by simp [Subgroup.mem_center_iff.mp hn.1 g.1])
      (Prod.ext (by simp [Subgroup.mem_center_iff.mp hn.2.1 g.2.1])
        (by simp [Subgroup.mem_center_iff.mp hn.2.2.1 g.2.2]))
    rwa [h]

/-- The triple central product of `G` with itself, amalgamating the three copies of the center. -/
abbrev TripleCentralProduct : Type u := (G × G × G) ⧸ centralTripleKer G

variable {G}

/-- Membership characterization of `ClaphamEmbedding.centralTripleKer`. -/
@[grind =]
theorem mem_centralTripleKer_iff {p : G × G × G} :
    p ∈ centralTripleKer G ↔ p.1 ∈ Subgroup.center G ∧ p.2.1 ∈ Subgroup.center G ∧
      p.2.2 ∈ Subgroup.center G ∧ p.1 * p.2.1 * p.2.2 = 1 := by rfl

/-- Canonical embedding of `G` into the first factor of `TripleCentralProduct G`. -/
def tripleEmb₁ : G →* TripleCentralProduct G :=
  (QuotientGroup.mk' (centralTripleKer G)).comp (MonoidHom.inl G (G × G))

/-- Definitional unfolding of `ClaphamEmbedding.tripleEmb₁`. -/
theorem tripleEmb₁_def : (tripleEmb₁ : G →* TripleCentralProduct G) =
    (QuotientGroup.mk' (centralTripleKer G)).comp (MonoidHom.inl G (G × G)) := by rfl

/-- Evaluation of `tripleEmb₁`. -/
@[simp, grind =]
theorem tripleEmb₁_apply (g : G) :
    tripleEmb₁ g = QuotientGroup.mk' (centralTripleKer G) (g, 1, 1) := by rfl

/-- Canonical embedding of `G` into the second factor of `TripleCentralProduct G`. -/
def tripleEmb₂ : G →* TripleCentralProduct G :=
  (QuotientGroup.mk' (centralTripleKer G)).comp
    ((MonoidHom.inr G (G × G)).comp (MonoidHom.inl G G))

/-- Definitional unfolding of `ClaphamEmbedding.tripleEmb₂`. -/
theorem tripleEmb₂_def : (tripleEmb₂ : G →* TripleCentralProduct G) =
    (QuotientGroup.mk' (centralTripleKer G)).comp
      ((MonoidHom.inr G (G × G)).comp (MonoidHom.inl G G)) := by rfl

/-- Evaluation of `tripleEmb₂`. -/
@[simp, grind =]
theorem tripleEmb₂_apply (g : G) :
    tripleEmb₂ g = QuotientGroup.mk' (centralTripleKer G) (1, g, 1) := by rfl

/-- Canonical embedding of `G` into the third factor of `TripleCentralProduct G`. -/
def tripleEmb₃ : G →* TripleCentralProduct G :=
  (QuotientGroup.mk' (centralTripleKer G)).comp
    ((MonoidHom.inr G (G × G)).comp (MonoidHom.inr G G))

/-- Definitional unfolding of `ClaphamEmbedding.tripleEmb₃`. -/
theorem tripleEmb₃_def : (tripleEmb₃ : G →* TripleCentralProduct G) =
    (QuotientGroup.mk' (centralTripleKer G)).comp
      ((MonoidHom.inr G (G × G)).comp (MonoidHom.inr G G)) := by rfl

/-- Evaluation of `tripleEmb₃`. -/
@[simp, grind =]
theorem tripleEmb₃_apply (g : G) :
    tripleEmb₃ g = QuotientGroup.mk' (centralTripleKer G) (1, 1, g) := by rfl

private lemma mk'_eq_one_iff (p : G × G × G) :
    QuotientGroup.mk' (centralTripleKer G) p = 1 ↔ p ∈ centralTripleKer G := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

/-- `tripleEmb₁` is injective. -/
theorem tripleEmb₁_injective : Function.Injective (tripleEmb₁ : G →* TripleCentralProduct G) := by
  rw [injective_iff_map_eq_one]; intro g hg; simpa using ((mk'_eq_one_iff (g, 1, 1)).mp hg).2.2.2

/-- `tripleEmb₂` is injective. -/
theorem tripleEmb₂_injective : Function.Injective (tripleEmb₂ : G →* TripleCentralProduct G) := by
  rw [injective_iff_map_eq_one]; intro g hg; simpa using ((mk'_eq_one_iff (1, g, 1)).mp hg).2.2.2

/-- `tripleEmb₃` is injective. -/
theorem tripleEmb₃_injective : Function.Injective (tripleEmb₃ : G →* TripleCentralProduct G) := by
  rw [injective_iff_map_eq_one]; intro g hg; simpa using ((mk'_eq_one_iff (1, 1, g)).mp hg).2.2.2

/-- Images of `tripleEmb₁` and `tripleEmb₂` commute elementwise. -/
theorem tripleEmb₁_mul_tripleEmb₂_comm (a b : G) :
    tripleEmb₁ a * tripleEmb₂ b = tripleEmb₂ b * tripleEmb₁ a := by
  simp only [tripleEmb₁_apply, tripleEmb₂_apply, ← map_mul]; congr 1; ext <;> simp

/-- Images of `tripleEmb₁` and `tripleEmb₃` commute elementwise. -/
theorem tripleEmb₁_mul_tripleEmb₃_comm (a b : G) :
    tripleEmb₁ a * tripleEmb₃ b = tripleEmb₃ b * tripleEmb₁ a := by
  simp only [tripleEmb₁_apply, tripleEmb₃_apply, ← map_mul]; congr 1; ext <;> simp

/-- Images of `tripleEmb₂` and `tripleEmb₃` commute elementwise. -/
theorem tripleEmb₂_mul_tripleEmb₃_comm (a b : G) :
    tripleEmb₂ a * tripleEmb₃ b = tripleEmb₃ b * tripleEmb₂ a := by
  simp only [tripleEmb₂_apply, tripleEmb₃_apply, ← map_mul]; congr 1; ext <;> simp

/-- All three canonical embeddings agree on `Subgroup.center G`. -/
theorem tripleEmb_eq_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) :
    tripleEmb₁ z = tripleEmb₂ z ∧ tripleEmb₂ z = tripleEmb₃ z := by
  refine ⟨eq_of_inv_mul_eq_one ?_, eq_of_inv_mul_eq_one ?_⟩
  · rw [tripleEmb₁_apply, tripleEmb₂_apply, ← map_inv, ← map_mul, mk'_eq_one_iff]
    exact ⟨by simp [inv_mem hz], by simp [hz], by simp, by simp⟩
  · rw [tripleEmb₂_apply, tripleEmb₃_apply, ← map_inv, ← map_mul, mk'_eq_one_iff]
    exact ⟨by simp, by simp [inv_mem hz], by simp [hz], by simp⟩

private lemma mk_eq_tripleEmb₁_of_mem_center {g₁ g₂ g₃ : G}
    (hg₂ : g₂ ∈ Subgroup.center G) (hg₃ : g₃ ∈ Subgroup.center G) :
    tripleEmb₁ (g₁ * g₂ * g₃) = QuotientGroup.mk' (centralTripleKer G) (g₁, g₂, g₃) := by
  refine eq_of_inv_mul_eq_one ?_
  rw [tripleEmb₁_apply, ← map_inv, ← map_mul, mk'_eq_one_iff, mem_centralTripleKer_iff]
  simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul,
    show (g₁ * g₂ * g₃)⁻¹ * g₁ = (g₂ * g₃)⁻¹ by
      rw [mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]]
  exact ⟨inv_mem (mul_mem hg₂ hg₃), hg₂, hg₃, by rw [mul_assoc, inv_mul_cancel]⟩

/-- The center of `TripleCentralProduct G` is `(Subgroup.center G).map tripleEmb₁`. -/
theorem center_tripleCentralProduct :
    Subgroup.center (TripleCentralProduct G) = (Subgroup.center G).map tripleEmb₁ := by
  ext x; obtain ⟨⟨a, b, c⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralTripleKer G) x
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ hzx ▸ Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩
  · have hc : ∀ y : G × G × G, y * (a, b, c) * y⁻¹ * (a, b, c)⁻¹ ∈ centralTripleKer G :=
      fun y ↦ (mk'_eq_one_iff _).mp <| by
        simp only [map_mul, map_inv]
        rw [Subgroup.mem_center_iff.mp hx (QuotientGroup.mk' (centralTripleKer G) y)]; group
    have ha : a ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      eq_of_mul_inv_eq_one (by simpa [mul_assoc] using (hc (g, 1, 1)).2.2.2)
    have hb : b ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      eq_of_mul_inv_eq_one (by simpa [mul_assoc] using (hc (1, g, 1)).2.2.2)
    have hcc : c ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
      eq_of_mul_inv_eq_one (by simpa [mul_assoc] using (hc (1, 1, g)).2.2.2)
    exact ⟨a * b * c, mul_mem (mul_mem ha hb) hcc, mk_eq_tripleEmb₁_of_mem_center hb hcc⟩
  · obtain ⟨⟨g₁, g₂, g₃⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralTripleKer G) y
    rw [tripleEmb₁_apply, ← map_mul, ← map_mul]
    congr 1; exact Prod.ext (Subgroup.mem_center_iff.mp hz g₁) (Prod.ext (by simp) (by simp))

/-- Characterization of membership in `tripleEmb₁.range`. -/
theorem mk_mem_tripleEmb₁_range_iff (g₁ g₂ g₃ : G) :
    QuotientGroup.mk' (centralTripleKer G) (g₁, g₂, g₃) ∈ tripleEmb₁.range ↔
      g₂ ∈ Subgroup.center G ∧ g₃ ∈ Subgroup.center G := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_,
    fun ⟨hg₂, hg₃⟩ ↦ ⟨g₁ * g₂ * g₃, mk_eq_tripleEmb₁_of_mem_center hg₂ hg₃⟩⟩
  have h := (mk'_eq_one_iff ((a, 1, 1)⁻¹ * (g₁, g₂, g₃))).mp <| by
    rw [map_mul, map_inv, ← tripleEmb₁_apply, ha, inv_mul_cancel]
  exact ⟨by simpa using h.2.1, by simpa using h.2.2.1⟩

/-- Characterization of membership in `tripleEmb₂.range`. -/
theorem mk_mem_tripleEmb₂_range_iff (g₁ g₂ g₃ : G) :
    QuotientGroup.mk' (centralTripleKer G) (g₁, g₂, g₃) ∈ tripleEmb₂.range ↔
      g₁ ∈ Subgroup.center G ∧ g₃ ∈ Subgroup.center G := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hg₁, hg₃⟩ ↦ ⟨g₁ * g₂ * g₃, eq_of_inv_mul_eq_one ?_⟩⟩
  · have h := (mk'_eq_one_iff ((1, a, 1)⁻¹ * (g₁, g₂, g₃))).mp <| by
      rw [map_mul, map_inv, ← tripleEmb₂_apply, ha, inv_mul_cancel]
    exact ⟨by simpa using h.1, by simpa using h.2.2.1⟩
  · rw [tripleEmb₂_apply, ← map_inv, ← map_mul, mk'_eq_one_iff, mem_centralTripleKer_iff]
    simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul,
      show (g₁ * g₂ * g₃)⁻¹ * g₂ = (g₁ * g₃)⁻¹ by
        rw [← Subgroup.mem_center_iff.mp hg₁ g₂, mul_assoc, mul_inv_rev, mul_assoc,
          inv_mul_cancel, mul_one]]
    exact ⟨hg₁, inv_mem (mul_mem hg₁ hg₃), hg₃, by
      rw [mul_inv_rev, ← mul_assoc, ← Subgroup.mem_center_iff.mp hg₁ g₃⁻¹]; group⟩

/-- Characterization of membership in `tripleEmb₃.range`. -/
theorem mk_mem_tripleEmb₃_range_iff (g₁ g₂ g₃ : G) :
    QuotientGroup.mk' (centralTripleKer G) (g₁, g₂, g₃) ∈ tripleEmb₃.range ↔
      g₁ ∈ Subgroup.center G ∧ g₂ ∈ Subgroup.center G := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hg₁, hg₂⟩ ↦ ⟨g₁ * g₂ * g₃, eq_of_inv_mul_eq_one ?_⟩⟩
  · have h := (mk'_eq_one_iff ((1, 1, a)⁻¹ * (g₁, g₂, g₃))).mp <| by
      rw [map_mul, map_inv, ← tripleEmb₃_apply, ha, inv_mul_cancel]
    exact ⟨by simpa using h.1, by simpa using h.2.1⟩
  · rw [tripleEmb₃_apply, ← map_inv, ← map_mul, mk'_eq_one_iff, mem_centralTripleKer_iff]
    simp only [Prod.inv_mk, Prod.mk_mul_mk, inv_one, one_mul,
      show (g₁ * g₂ * g₃)⁻¹ * g₃ = (g₁ * g₂)⁻¹ by
        rw [← Subgroup.mem_center_iff.mp (mul_mem hg₁ hg₂) g₃, mul_inv_rev, mul_assoc,
          inv_mul_cancel, mul_one]]
    exact ⟨hg₁, hg₂, inv_mem (mul_mem hg₁ hg₂), mul_inv_cancel _⟩

private def tripleProj₁ {n : ℕ} : FreeGroup (Fin n ⊕ Fin n ⊕ Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun | Sum.inl i => FreeGroup.of i | Sum.inr _ => 1

private def tripleProj₂ {n : ℕ} : FreeGroup (Fin n ⊕ Fin n ⊕ Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun | Sum.inr (Sum.inl i) => FreeGroup.of i | _ => 1

private def tripleProj₃ {n : ℕ} : FreeGroup (Fin n ⊕ Fin n ⊕ Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun | Sum.inr (Sum.inr i) => FreeGroup.of i | _ => 1

private lemma computable_tripleProj {n : ℕ} :
    Computable (tripleProj₁ (n := n)) ∧ Computable (tripleProj₂ (n := n)) ∧
      Computable (tripleProj₃ (n := n)) :=
  ⟨FreeGroup.computable_lift (Primrec.dom_finite _).to_comp,
   FreeGroup.computable_lift (Primrec.dom_finite _).to_comp,
   FreeGroup.computable_lift (Primrec.dom_finite _).to_comp⟩

private def tripleSurj {n : ℕ} (φ : FreeGroup (Fin n) →* G) :
    FreeGroup (Fin n ⊕ Fin n ⊕ Fin n) →* TripleCentralProduct G :=
  (QuotientGroup.mk' (centralTripleKer G)).comp <|
    (φ.comp tripleProj₁).prod ((φ.comp tripleProj₂).prod (φ.comp tripleProj₃))

private lemma tripleSurj_surjective {n : ℕ} {φ : FreeGroup (Fin n) →* G}
    (hφ : Function.Surjective φ) : Function.Surjective (tripleSurj φ) := by
  let ψ := (φ.comp tripleProj₁).prod ((φ.comp tripleProj₂).prod (φ.comp tripleProj₃))
  have h1 : ∀ w, ψ (FreeGroup.map Sum.inl w) = (φ w, 1, 1) := DFunLike.congr_fun
    (by ext i <;> simp [ψ, tripleProj₁, tripleProj₂, tripleProj₃] :
      ψ.comp (FreeGroup.map Sum.inl) = (MonoidHom.inl G (G × G)).comp φ)
  have h2 : ∀ w, ψ (FreeGroup.map (Sum.inr ∘ Sum.inl) w) = (1, φ w, 1) := DFunLike.congr_fun
    (by ext i <;> simp [ψ, tripleProj₁, tripleProj₂, tripleProj₃] :
      ψ.comp (FreeGroup.map (Sum.inr ∘ Sum.inl)) =
        ((MonoidHom.inr G (G × G)).comp (MonoidHom.inl G G)).comp φ)
  have h3 : ∀ w, ψ (FreeGroup.map (Sum.inr ∘ Sum.inr) w) = (1, 1, φ w) := DFunLike.congr_fun
    (by ext i <;> simp [ψ, tripleProj₁, tripleProj₂, tripleProj₃] :
      ψ.comp (FreeGroup.map (Sum.inr ∘ Sum.inr)) =
        ((MonoidHom.inr G (G × G)).comp (MonoidHom.inr G G)).comp φ)
  intro x; obtain ⟨⟨g₁, g₂, g₃⟩, rfl⟩ := QuotientGroup.mk'_surjective (centralTripleKer G) x
  obtain ⟨w₁, rfl⟩ := hφ g₁; obtain ⟨w₂, rfl⟩ := hφ g₂; obtain ⟨w₃, rfl⟩ := hφ g₃
  refine ⟨FreeGroup.map Sum.inl w₁ * FreeGroup.map (Sum.inr ∘ Sum.inl) w₂ *
    FreeGroup.map (Sum.inr ∘ Sum.inr) w₃, ?_⟩
  change QuotientGroup.mk' (centralTripleKer G) (ψ _) = _
  congr 1; rw [map_mul, map_mul, h1, h2, h3]; ext <;> simp

/-- `TripleCentralProduct G` has solvable word problem when `G` has solvable word problem and
decidable center membership. -/
theorem hasSolvableWordProblem_tripleCentralProduct (hWP : Group.HasSolvableWordProblem G)
    (hZ : Group.HasDecidableMem (Subgroup.center G : Set G)) :
    Group.HasSolvableWordProblem (TripleCentralProduct G) := by
  obtain ⟨n, φ, hφ, hWP_c⟩ := hWP
  have hZ_c := (Group.hasDecidableMem_iff_of_surjective hφ).mp hZ
  obtain ⟨hp₁, hp₂, hp₃⟩ := computable_tripleProj (n := n)
  rw [Group.hasSolvableWordProblem_iff_of_surjective (tripleSurj_surjective hφ)]
  refine ((ComputablePred.computable_of_manyOneReducible
    ⟨tripleProj₁, hp₁, fun _ ↦ Iff.rfl⟩ hZ_c).and
    ((ComputablePred.computable_of_manyOneReducible
        ⟨tripleProj₂, hp₂, fun _ ↦ Iff.rfl⟩ hZ_c).and
      ((ComputablePred.computable_of_manyOneReducible
          ⟨tripleProj₃, hp₃, fun _ ↦ Iff.rfl⟩ hZ_c).and
        (ComputablePred.computable_of_manyOneReducible
          ⟨fun w ↦ tripleProj₁ w * tripleProj₂ w * tripleProj₃ w, (hp₁.mul hp₂).mul hp₃,
            fun _ ↦ Iff.rfl⟩ hWP_c)))).of_eq fun w ↦ ?_
  change _ ↔ QuotientGroup.mk' (centralTripleKer G)
    (φ (tripleProj₁ w), φ (tripleProj₂ w), φ (tripleProj₃ w)) = 1
  rw [mk'_eq_one_iff, mem_centralTripleKer_iff, map_mul, map_mul]; rfl

private lemma hasDecidableMem_tripleFactor_pair {n : ℕ} {φ : FreeGroup (Fin n) →* G}
    (hφ : Function.Surjective φ) (hZ : Group.HasDecidableMem (Subgroup.center G : Set G))
    {S : Set (TripleCentralProduct G)}
    {pa pb : FreeGroup (Fin n ⊕ Fin n ⊕ Fin n) → FreeGroup (Fin n)}
    (hpa : Computable pa) (hpb : Computable pb)
    (hiff : ∀ w, tripleSurj φ w ∈ S ↔
      φ (pa w) ∈ Subgroup.center G ∧ φ (pb w) ∈ Subgroup.center G) :
    Group.HasDecidableMem S := by
  have hZ_c := (Group.hasDecidableMem_iff_of_surjective hφ).mp hZ
  rw [Group.hasDecidableMem_iff_of_surjective (tripleSurj_surjective hφ)]
  exact ((ComputablePred.computable_of_manyOneReducible ⟨pa, hpa, fun _ ↦ Iff.rfl⟩ hZ_c).and
    (ComputablePred.computable_of_manyOneReducible ⟨pb, hpb, fun _ ↦ Iff.rfl⟩ hZ_c)).of_eq
      fun w ↦ (hiff w).symm

/-- Decidable membership in `tripleEmb₁.range`. -/
theorem hasDecidableMem_tripleEmb₁_range (hWP : Group.HasSolvableWordProblem G)
    (hZ : Group.HasDecidableMem (Subgroup.center G : Set G)) :
    Group.HasDecidableMem ((tripleEmb₁ : G →* TripleCentralProduct G).range :
      Set (TripleCentralProduct G)) := by
  obtain ⟨n, φ, hφ, _⟩ := hWP; obtain ⟨_, hp₂, hp₃⟩ := computable_tripleProj (n := n)
  exact hasDecidableMem_tripleFactor_pair hφ hZ hp₂ hp₃ fun _ ↦ mk_mem_tripleEmb₁_range_iff ..

/-- Decidable membership in `tripleEmb₂.range`. -/
theorem hasDecidableMem_tripleEmb₂_range (hWP : Group.HasSolvableWordProblem G)
    (hZ : Group.HasDecidableMem (Subgroup.center G : Set G)) :
    Group.HasDecidableMem ((tripleEmb₂ : G →* TripleCentralProduct G).range :
      Set (TripleCentralProduct G)) := by
  obtain ⟨n, φ, hφ, _⟩ := hWP; obtain ⟨hp₁, _, hp₃⟩ := computable_tripleProj (n := n)
  exact hasDecidableMem_tripleFactor_pair hφ hZ hp₁ hp₃ fun _ ↦ mk_mem_tripleEmb₂_range_iff ..

/-- Decidable membership in `tripleEmb₃.range`. -/
theorem hasDecidableMem_tripleEmb₃_range (hWP : Group.HasSolvableWordProblem G)
    (hZ : Group.HasDecidableMem (Subgroup.center G : Set G)) :
    Group.HasDecidableMem ((tripleEmb₃ : G →* TripleCentralProduct G).range :
      Set (TripleCentralProduct G)) := by
  obtain ⟨n, φ, hφ, _⟩ := hWP; obtain ⟨hp₁, hp₂, _⟩ := computable_tripleProj (n := n)
  exact hasDecidableMem_tripleFactor_pair hφ hZ hp₁ hp₂ fun _ ↦ mk_mem_tripleEmb₃_range_iff ..

end TripleCentralProduct

/-! ### 2. Reflexive HNN Double-Copy Subgroup -/

section DoubleCopy

private def buildDoubleWord {G K α : Type*} [Group G] [Group K] (lift : K → FreeGroup α)
    (ι : G →* K) : K → List (G ⊕ G) → FreeGroup α × List (Bool × FreeGroup α)
  | cur, [] => (lift cur, [])
  | cur, Sum.inl g :: rest => buildDoubleWord lift ι (cur * ι g) rest
  | cur, Sum.inr g :: rest =>
    let r := buildDoubleWord lift ι 1 rest; (lift cur, (false, lift (ι g)) :: (true, r.1) :: r.2)

private lemma buildDoubleWord_eval {G K α : Type*} [Group G] [Group K] {φ : FreeGroup α →* K}
    {lift : K → FreeGroup α} (hlift : ∀ k, φ (lift k) = k) {ι : G →* K} {L : Subgroup K}
    {H : Subgroup G} (hcomm : ∀ h ∈ H, HNNExtension.of (φ := MulEquiv.refl L) (ι h) =
      HNNExtension.t⁻¹ * HNNExtension.of (φ := MulEquiv.refl L) (ι h) * HNNExtension.t)
    (cur : K) (l : List (G ⊕ G)) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    let j₂ := (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
    hnnWordEval φ (MulEquiv.refl L) (buildDoubleWord lift ι cur l) =
      HNNExtension.of (φ := MulEquiv.refl L) cur *
        AmalgProd.lift j₁ j₂ (by ext ⟨h, hh⟩; exact hcomm h hh)
          (AmalgProd.eval H.subtype H.subtype l) := by
  induction l generalizing cur with
  | nil => simp [buildDoubleWord, hlift]
  | cons x rest ih => cases x with
    | inl g => simpa [buildDoubleWord, map_mul, mul_assoc] using ih (cur * ι g)
    | inr g =>
      simp only [buildDoubleWord, hnnWordEval_cons, Bool.false_eq_true, ↓reduceIte, hlift,
        AmalgProd.eval_cons, Sum.elim_inr, map_mul, AmalgProd.lift_inr, MonoidHom.comp_apply]
      rw [ih 1]; simp [mul_assoc]

private lemma buildDoubleWord_mem_and_signs {G K α : Type*} [Group G] [Group K]
    {φ : FreeGroup α →* K} {lift : K → FreeGroup α} (hlift : ∀ k, φ (lift k) = k) (ι : G →* K)
    {cur : K} (hcur : cur ∈ ι.range) (l : List (G ⊕ G)) :
    φ (buildDoubleWord lift ι cur l).1 ∈ ι.range ∧
      (∀ p ∈ (buildDoubleWord lift ι cur l).2, φ p.2 ∈ ι.range) ∧
      ∃ r : ℕ, (buildDoubleWord lift ι cur l).2.map Prod.fst =
        (List.replicate r [false, true]).flatten := by
  induction l generalizing cur with
  | nil => exact ⟨by simpa [buildDoubleWord, hlift] using hcur,
      fun _ h ↦ by simp [buildDoubleWord] at h, ⟨0, by simp [buildDoubleWord]⟩⟩
  | cons x rest ih => cases x with
    | inl g => exact ih (ι.range.mul_mem hcur ⟨g, rfl⟩)
    | inr g =>
      obtain ⟨hr1, hr2, r, hr⟩ := ih ι.range.one_mem
      refine ⟨by simpa [buildDoubleWord, hlift] using hcur, fun p hp ↦ ?_,
        r + 1, by simp [buildDoubleWord, List.replicate_succ, hr]⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨g, (hlift _).symm⟩
      · exact (List.mem_cons.mp hp).elim (· ▸ hr1) (hr2 p)

private lemma buildDoubleWord_pinchFree {G K α : Type*} [Group G] [Group K] {φ : FreeGroup α →* K}
    {lift : K → FreeGroup α} (hlift : ∀ k, φ (lift k) = k) {ι : G →* K}
    {L : Subgroup K} {H : Subgroup G} (hι : Function.Injective ι)
    (hinf : ι.range ⊓ L = H.map ι) (cur : K) (l : List (G ⊕ G))
    (hl : AmalgProd.IsAlternatingReduced H.subtype H.subtype l) :
    IsHNNPinchFree φ L L (buildDoubleWord lift ι cur l).2 ∧
    ((buildDoubleWord lift ι cur l).2 ≠ [] →
      ∀ x ∈ l.head?, x.isLeft = true → cur = 1 → φ (buildDoubleWord lift ι cur l).1 ∉ L) := by
  have hnotL : ∀ g : G, g ∉ H.subtype.range → ι g ∉ L := fun g hg hL ↦ by
    obtain ⟨h, hh, hheq⟩ : ι g ∈ H.map ι := hinf ▸ ⟨⟨g, rfl⟩, hL⟩; exact hg ⟨⟨h, hh⟩, hι hheq⟩
  induction l generalizing cur with
  | nil => simp [buildDoubleWord]
  | cons x rest ih =>
    have hrest : AmalgProd.IsAlternatingReduced H.subtype H.subtype rest :=
      ⟨hl.1.tail, fun z hz ↦ hl.2 z (List.mem_cons_of_mem x hz)⟩
    cases x with
    | inl g =>
      refine ⟨(ih (cur * ι g) hrest).1, fun hne _ _ _ hcur1 ↦ ?_⟩
      cases rest with
      | nil => simp [buildDoubleWord] at hne
      | cons y _ => cases y with
        | inl _ => have := (List.isChain_cons_cons.mp hl.1).1; simp at this
        | inr _ =>
          subst hcur1
          simpa [buildDoubleWord, hlift] using hnotL g (hl.2 _ (List.mem_cons_self ..))
    | inr g =>
      obtain ⟨hpf, hnot1⟩ := ih 1 hrest
      refine ⟨(isHNNPinchFree_cons_cons φ).mpr ⟨⟨by simp, fun _ _ ↦ by
        simpa [hlift] using hnotL g (hl.2 _ (List.mem_cons_self ..))⟩, ?_⟩, fun _ x hx hxL _ ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx; simp at hxL⟩
      cases hrl : (buildDoubleWord lift ι 1 rest).2 with
      | nil => exact isHNNPinchFree_singleton φ L L _
      | cons q qs =>
        refine (isHNNPinchFree_cons_cons φ).mpr ⟨⟨fun _ _ ↦ ?_, by simp⟩, hrl ▸ hpf⟩
        cases rest with
        | nil => simp [buildDoubleWord] at hrl
        | cons y _ =>
          exact hnot1 (by simp [hrl]) y (by simp)
            (by have := (List.isChain_cons_cons.mp hl.1).1; cases y <;> simp_all) rfl

private lemma range_amalgProd_lift {G H Q : Type*} [Group G] [Group H] [Group Q]
    {f₁ f₂ : H →* G} {j₁ j₂ : G →* Q} (hcomm : j₁.comp f₁ = j₂.comp f₂) :
    (AmalgProd.lift j₁ j₂ hcomm).range = j₁.range ⊔ j₂.range := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; induction x using AmalgProd.induction_on with
      | inl g => exact Subgroup.mem_sup_left ⟨g, by simp⟩
      | inr g => exact Subgroup.mem_sup_right ⟨g, by simp⟩
      | mul _ _ a b => rw [map_mul]; exact mul_mem a b)
    (sup_le (by rintro _ ⟨g, rfl⟩; exact ⟨AmalgProd.inl _ _ g, by simp⟩)
      (by rintro _ ⟨g, rfl⟩; exact ⟨AmalgProd.inr _ _ g, by simp⟩))

private lemma doubleCopy_hcomm {G K : Type*} [Group G] [Group K] {ι : G →* K} {L : Subgroup K}
    {H : Subgroup G} (hinf : ι.range ⊓ L = H.map ι) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    j₁.comp H.subtype = ((MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁).comp H.subtype := by
  ext ⟨h, hh⟩; have hL : ι h ∈ L := (show ι h ∈ ι.range ⊓ L from hinf ▸ ⟨h, hh, rfl⟩).2
  simpa using HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L) ⟨ι h, hL⟩

private lemma injective_doubleCopy_amalgProd {G K : Type*} [Group G] [Group K]
    {ι : G →* K} {L : Subgroup K} {H : Subgroup G} (hι : Function.Injective ι)
    (hinf : ι.range ⊓ L = H.map ι) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    let j₂ := (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
    Function.Injective (AmalgProd.lift j₁ j₂ (doubleCopy_hcomm hinf)) := by
  intro j₁ j₂; rw [injective_iff_map_eq_one]; intro x hx
  obtain ⟨h, l, hred, rfl⟩ := AmalgProd.exists_base_mul_alternatingReduced
    Subtype.val_injective Subtype.val_injective x
  let φK : FreeGroup K →* K := FreeGroup.lift id
  have hlift : ∀ k : K, φK (FreeGroup.of k) = k := fun k ↦ by simp [φK]
  have hev := buildDoubleWord_eval (φ := φK) hlift (L := L) (H := H)
    (fun a ha ↦ DFunLike.congr_fun (doubleCopy_hcomm hinf) ⟨a, ha⟩) (ι h) l
  have hpf := (buildDoubleWord_pinchFree (φ := φK) hlift hι hinf (ι h) l hred).1
  have hnil : (buildDoubleWord FreeGroup.of ι (ι h) l).2 = [] := by
    by_contra hne
    exact hnnWordEval_ne_one_of_isHNNPinchFree φK (MulEquiv.refl L) hpf hne
      (by rw [hev, ← hx, map_mul, AmalgProd.lift_inl]; rfl)
  cases l with
  | nil =>
    simp only [AmalgProd.eval_nil, mul_one, AmalgProd.lift_inl, j₁, MonoidHom.comp_apply] at hx
    have hh1 : (h : G) = 1 := hι (HNNExtension.of_injective (MulEquiv.refl L) (by simpa using hx))
    simp [hh1]
  | cons y rest => cases y with
    | inr _ => simp [buildDoubleWord] at hnil
    | inl g => cases rest with
      | nil =>
        simp only [AmalgProd.eval_cons, AmalgProd.eval_nil, mul_one, Sum.elim_inl, ← map_mul,
          AmalgProd.lift_inl, j₁, MonoidHom.comp_apply] at hx
        have hg1 : (h : G) * g = 1 :=
          hι (HNNExtension.of_injective (MulEquiv.refl L) (by simpa using hx))
        exact (hred.2 _ (List.mem_cons_self ..)
          ⟨h⁻¹, (eq_inv_of_mul_eq_one_right hg1).symm⟩).elim
      | cons z _ => cases z with
        | inl _ => have := (List.isChain_cons_cons.mp hred.1).1; simp at this
        | inr _ => simp [buildDoubleWord] at hnil

/-- Universal property of the double-copy subgroup `M = j₁.range ⊔ j₂.range` inside the reflexive
HNN extension `K₁ = HNNExtension K L L (MulEquiv.refl L)`: any two homomorphisms `ψ₁, ψ₂ : G →* Q`
agreeing on `H` glue to a homomorphism `ψ : M →* Q` matching `ψ₁` on `j₁` and `ψ₂` on `j₂`. -/
theorem exists_doubleCopy_hom {G K Q : Type*} [Group G] [Group K] [Group Q]
    {ι : G →* K} {L : Subgroup K} {H : Subgroup G}
    (hι : Function.Injective ι) (hinf : ι.range ⊓ L = H.map ι)
    (ψ₁ ψ₂ : G →* Q) (hψ : ∀ h ∈ H, ψ₁ h = ψ₂ h) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    let j₂ : G →* HNNExtension K L L (MulEquiv.refl L) :=
      (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
    ∃ ψ : (j₁.range ⊔ j₂.range : Subgroup (HNNExtension K L L (MulEquiv.refl L))) →* Q,
      (∀ w : G, ψ ⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ = ψ₁ w) ∧
      (∀ w : G, ψ ⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ = ψ₂ w) := by
  intro j₁ j₂; have hcomm := doubleCopy_hcomm hinf
  let eAM : AmalgProd H.subtype H.subtype ≃* (j₁.range ⊔ j₂.range : Subgroup _) :=
    (MonoidHom.ofInjective (injective_doubleCopy_amalgProd hι hinf)).trans
      (MulEquiv.subgroupCongr (range_amalgProd_lift hcomm))
  let liftΨ : AmalgProd H.subtype H.subtype →* Q :=
    AmalgProd.lift ψ₁ ψ₂ (by ext ⟨h, hh⟩; exact hψ h hh)
  refine ⟨liftΨ.comp eAM.symm.toMonoidHom, fun w ↦ ?_, fun w ↦ ?_⟩
  · have h1 : eAM (AmalgProd.inl H.subtype H.subtype w) =
        ⟨j₁ w, Subgroup.mem_sup_left ⟨w, rfl⟩⟩ :=
      Subtype.ext (AmalgProd.lift_inl j₁ j₂ hcomm w)
    rw [MonoidHom.comp_apply, ← h1]; simp [liftΨ]
  · have h2 : eAM (AmalgProd.inr H.subtype H.subtype w) =
        ⟨j₂ w, Subgroup.mem_sup_right ⟨w, rfl⟩⟩ :=
      Subtype.ext (AmalgProd.lift_inr j₁ j₂ hcomm w)
    rw [MonoidHom.comp_apply, ← h2]; simp [liftΨ]

private def altSigns {α : Type*} : Bool → List (Bool × α) → Prop
  | exp, [] => exp = false | exp, (b, _) :: rest => b = exp ∧ altSigns (!exp) rest

private lemma altSigns_iff_replicate {α : Type*} (l : List (Bool × α)) :
    altSigns false l ↔ ∃ r : ℕ, l.map Prod.fst = (List.replicate r [false, true]).flatten := by
  constructor
  · intro h; match l with
    | [] => exact ⟨0, by simp⟩
    | [(_, _)] => simp [altSigns] at h
    | (_, _) :: (_, _) :: rest =>
      simp only [altSigns, Bool.not_false, Bool.not_true] at h; rcases h with ⟨rfl, rfl, hrest⟩
      obtain ⟨r, hr⟩ := (altSigns_iff_replicate rest).mp hrest
      exact ⟨r + 1, by simp [List.replicate_succ, hr]⟩
  · rintro ⟨r, hr⟩; induction r generalizing l with
    | zero => simp only [List.replicate_zero, List.flatten_nil, List.map_eq_nil_iff] at hr
              subst hr; rfl
    | succ r ih =>
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append] at hr
      rcases l with _ | ⟨⟨b₁, _⟩, _ | ⟨⟨b₂, _⟩, rest⟩⟩
      · simp at hr
      · simp at hr
      · simp only [List.map_cons, List.cons.injEq] at hr
        rcases hr with ⟨rfl, rfl, hrest⟩; exact ⟨rfl, rfl, ih rest hrest⟩

private def hasFactorChain {K : Type*} [Group K] (L R : Subgroup K) {n : ℕ}
    (φK : FreeGroup (Fin n) →* K) : K → FreeGroup (Fin n) → List (Bool × FreeGroup (Fin n)) → Prop
  | cur, k₀, [] => cur * φK k₀ ∈ R
  | cur, k₀, (_, k₁) :: rest =>
    ∃ ℓ ∈ L, cur * φK k₀ * ℓ⁻¹ ∈ R ∧ hasFactorChain L R φK ℓ k₁ rest

private lemma hasFactorChain_congr {K : Type*} [Group K] {L R : Subgroup K} {n : ℕ}
    {φK : FreeGroup (Fin n) →* K} {c₁ c₂ : K} (hdiff : c₁ * c₂⁻¹ ∈ R)
    (k₀ : FreeGroup (Fin n)) (l : List (Bool × FreeGroup (Fin n))) :
    hasFactorChain L R φK c₁ k₀ l ↔ hasFactorChain L R φK c₂ k₀ l := by
  have hdiff' : c₂ * c₁⁻¹ ∈ R := by
    rw [show c₂ * c₁⁻¹ = (c₁ * c₂⁻¹)⁻¹ by simp [mul_inv_rev]]; exact R.inv_mem hdiff
  have step : ∀ y : K, c₁ * y ∈ R ↔ c₂ * y ∈ R := fun y ↦
    ⟨fun h ↦ by simpa [mul_assoc] using R.mul_mem hdiff' h,
     fun h ↦ by simpa [mul_assoc] using R.mul_mem hdiff h⟩
  cases l with
  | nil => exact step (φK k₀)
  | cons _ _ =>
    exact exists_congr fun ℓ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ by
      simpa only [mul_assoc] using step (φK k₀ * ℓ⁻¹)

private def greedyCheck {K : Type*} [Group K] (L R : Subgroup K) {n : ℕ}
    (φK : FreeGroup (Fin n) →* K) (split : FreeGroup (Fin n) → FreeGroup (Fin n)) :
    Bool → FreeGroup (Fin n) → FreeGroup (Fin n) → List (Bool × FreeGroup (Fin n)) → Prop
  | exp, cur, prevK, [] => exp = false ∧ φK (cur * prevK) ∈ R
  | exp, cur, prevK, (b, k₁) :: rest =>
    b = exp ∧ φK (cur * prevK) ∈ (R : Set K) * (L : Set K) ∧
      greedyCheck L R φK split (!exp) (split (cur * prevK)) k₁ rest

private lemma greedyCheck_iff {K : Type*} [Group K] {L R : Subgroup K} {n : ℕ}
    {φK : FreeGroup (Fin n) →* K} {split : FreeGroup (Fin n) → FreeGroup (Fin n)}
    (hsplit : ∀ w, φK w ∈ (R : Set K) * (L : Set K) →
      φK (split w) ∈ L ∧ φK w * (φK (split w))⁻¹ ∈ R)
    (exp : Bool) (cur prevK : FreeGroup (Fin n)) (hcur : φK cur ∈ L)
    (l : List (Bool × FreeGroup (Fin n))) :
    greedyCheck L R φK split exp cur prevK l ↔
      altSigns exp l ∧ hasFactorChain L R φK (φK cur) prevK l := by
  induction l generalizing exp cur prevK with
  | nil => simp [greedyCheck, altSigns, hasFactorChain, map_mul]
  | cons p rest ih =>
    rcases p with ⟨b, k₁⟩; simp only [greedyCheck, altSigns, hasFactorChain]
    refine ⟨fun ⟨rfl, hRL, hrest⟩ ↦ ?_, fun ⟨⟨rfl, halt⟩, ⟨ℓ, hℓL, hR, hch⟩⟩ ↦ ?_⟩
    · obtain ⟨hspL, hspR⟩ := hsplit (cur * prevK) hRL
      obtain ⟨halt, hch⟩ := (ih (!b) (split (cur * prevK)) k₁ hspL).mp hrest
      exact ⟨⟨rfl, halt⟩, ⟨φK (split (cur * prevK)), hspL, by simpa [map_mul] using hspR, hch⟩⟩
    · have hRL : φK (cur * prevK) ∈ (R : Set K) * (L : Set K) :=
        ⟨φK cur * φK prevK * ℓ⁻¹, hR, ℓ, hℓL, by simp [map_mul, mul_assoc]⟩
      obtain ⟨hspL, hspR⟩ := hsplit (cur * prevK) hRL
      have hdiff : φK (split (cur * prevK)) * ℓ⁻¹ ∈ R := by
        simpa [map_mul, mul_inv_rev, mul_assoc] using R.mul_mem (R.inv_mem hspR) hR
      exact ⟨rfl, hRL, (ih (!b) (split (cur * prevK)) k₁ hspL).mpr
        ⟨halt, (hasFactorChain_congr hdiff k₁ rest).mpr hch⟩⟩

private lemma hasFactorChain_of_eval_eq {K : Type*} [Group K] {L R : Subgroup K} {n : ℕ}
    {φK : FreeGroup (Fin n) →* K} (hφK : Function.Surjective φK)
    (curW k₀ : FreeGroup (Fin n)) (hcur : φK curW ∈ L) (l : List (Bool × FreeGroup (Fin n)))
    (hpf : IsHNNPinchFree φK L L l) (d₀ : FreeGroup (Fin n)) (hd₀ : φK d₀ ∈ R)
    (l_d : List (Bool × FreeGroup (Fin n))) (hl_d_R : ∀ p ∈ l_d, φK p.2 ∈ R)
    (hpf_d : IsHNNPinchFree φK L L l_d)
    (heq : hnnWordEval φK (MulEquiv.refl L) (curW * k₀, l) =
      hnnWordEval φK (MulEquiv.refl L) (d₀, l_d)) :
    l.map Prod.fst = l_d.map Prod.fst ∧ hasFactorChain L R φK (φK curW) k₀ l := by
  induction l generalizing curW k₀ d₀ l_d with
  | nil =>
    obtain ⟨hfst, _⟩ := hnnWordEval_map_fst_eq_of_eq φK (MulEquiv.refl L) hpf hpf_d heq
    have hld : l_d = [] := List.map_eq_nil_iff.mp hfst.symm
    subst hld; simp only [hnnWordEval_nil] at heq
    exact ⟨rfl, by
      change φK curW * φK k₀ ∈ R; rw [← map_mul, HNNExtension.of_injective _ heq]; exact hd₀⟩
  | cons p rest ih =>
    rcases p with ⟨b, k₁⟩
    obtain ⟨hfst, hhead⟩ := hnnWordEval_map_fst_eq_of_eq φK (MulEquiv.refl L) hpf hpf_d heq
    rcases l_d with _ | ⟨⟨b', d₁⟩, rest_d⟩
    · simp at hfst
    · simp only [List.map_cons, List.cons.injEq] at hfst; rcases hfst with ⟨rfl, _⟩
      have hcos : (φK (curW * k₀))⁻¹ * φK d₀ ∈ L := by
        have h' := hhead b (by simp); cases b <;> simpa using h'
      set ℓ : K := (φK d₀)⁻¹ * (φK curW * φK k₀)
      have hℓL : ℓ ∈ L := by
        rw [show ℓ = ((φK (curW * k₀))⁻¹ * φK d₀)⁻¹ by simp [ℓ, map_mul, mul_inv_rev]]
        exact L.inv_mem hcos
      obtain ⟨ℓW, hℓW⟩ := hφK ℓ
      set tB : HNNExtension K L L (MulEquiv.refl L) :=
        if b then HNNExtension.t else HNNExtension.t⁻¹
      have hℓ_comm : HNNExtension.of (φ := MulEquiv.refl L) ℓ * tB =
          tB * HNNExtension.of (φ := MulEquiv.refl L) ℓ := by cases b with
        | false => simpa [tB] using HNNExtension.of_mul_inv_t (φ := MulEquiv.refl L) ⟨ℓ, hℓL⟩
        | true => simpa [tB] using (HNNExtension.t_mul_of (φ := MulEquiv.refl L) ⟨ℓ, hℓL⟩).symm
      have hstep : hnnWordEval φK (MulEquiv.refl L) (ℓW * k₁, rest) =
          hnnWordEval φK (MulEquiv.refl L) (d₁, rest_d) := by
        have h2 : HNNExtension.of (φK d₀) * (tB * (HNNExtension.of ℓ *
            hnnWordEval φK (MulEquiv.refl L) (k₁, rest))) =
            HNNExtension.of (φK d₀) * (tB * hnnWordEval φK (MulEquiv.refl L) (d₁, rest_d)) := by
          calc _ = HNNExtension.of (φK d₀ * ℓ) * tB *
                  hnnWordEval φK (MulEquiv.refl L) (k₁, rest) := by
                rw [← mul_assoc tB, ← hℓ_comm, ← mul_assoc, ← mul_assoc, ← map_mul]
            _ = hnnWordEval φK (MulEquiv.refl L) (curW * k₀, (b, k₁) :: rest) := by
                rw [hnnWordEval_cons, show φK d₀ * ℓ = φK (curW * k₀) by simp [ℓ, map_mul]]
            _ = _ := by rw [heq, hnnWordEval_cons, mul_assoc]
        rw [show hnnWordEval φK (MulEquiv.refl L) (ℓW * k₁, rest) =
          HNNExtension.of (φK ℓW) * hnnWordEval φK (MulEquiv.refl L) (k₁, rest) by
            simp [hnnWordEval_def, map_mul, mul_assoc], hℓW]
        exact mul_left_cancel (mul_left_cancel h2)
      obtain ⟨hrest_fst, hrest_ch⟩ := ih ℓW k₁ (hℓW ▸ hℓL)
        (by rw [isHNNPinchFree_def] at hpf ⊢; exact hpf.tail) d₁
        (hl_d_R (b, d₁) (List.mem_cons_self ..)) rest_d
        (fun q hq ↦ hl_d_R q (List.mem_cons_of_mem _ hq))
        (by rw [isHNNPinchFree_def] at hpf_d ⊢; exact hpf_d.tail) hstep
      exact ⟨by simp [hrest_fst], ℓ, hℓL,
        by simpa [ℓ, mul_assoc] using hd₀, hℓW ▸ hrest_ch⟩

private lemma mem_doubleCopy_of_altSigns_and_hasFactorChain {G K : Type*} [Group G] [Group K]
    {ι : G →* K} {L : Subgroup K} {n : ℕ} {φK : FreeGroup (Fin n) →* K}
    (cur : K) (k₀ : FreeGroup (Fin n)) (l : List (Bool × FreeGroup (Fin n)))
    (halt : altSigns false l) (hch : hasFactorChain L ι.range φK cur k₀ l) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    let j₂ := (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
    HNNExtension.of (φ := MulEquiv.refl L) cur * hnnWordEval φK (MulEquiv.refl L) (k₀, l) ∈
      j₁.range ⊔ j₂.range := by
  intro j₁ j₂; match l with
  | [] => obtain ⟨g, hg⟩ := hch; exact Subgroup.mem_sup_left ⟨g, by
      simp only [j₁, MonoidHom.comp_apply, hnnWordEval_nil, ← map_mul, hg]⟩
  | [(_, _)] => simp [altSigns] at halt
  | (_, k₁) :: (_, k₂) :: rest =>
    simp only [altSigns, Bool.not_false, Bool.not_true] at halt
    rcases halt with ⟨rfl, rfl, halt_rest⟩
    rcases hch with ⟨ℓ₁, hℓ₁L, ⟨g₀, hg₀⟩, ⟨ℓ₂, hℓ₂L, ⟨g₁, hg₁⟩, hch_rest⟩⟩
    have hih := mem_doubleCopy_of_altSigns_and_hasFactorChain (ι := ι) ℓ₂ k₂ rest halt_rest hch_rest
    have hℓ₁t : HNNExtension.of (φ := MulEquiv.refl L) ℓ₁ * HNNExtension.t⁻¹ =
        HNNExtension.t⁻¹ * HNNExtension.of (φ := MulEquiv.refl L) ℓ₁ := by
      simpa using HNNExtension.of_mul_inv_t (φ := MulEquiv.refl L) ⟨ℓ₁, hℓ₁L⟩
    have hℓ₂t : HNNExtension.of (φ := MulEquiv.refl L) ℓ₂ * HNNExtension.t =
        HNNExtension.t * HNNExtension.of (φ := MulEquiv.refl L) ℓ₂ := by
      simpa using (HNNExtension.t_mul_of (φ := MulEquiv.refl L) ⟨ℓ₂, hℓ₂L⟩).symm
    have hrew : HNNExtension.of (φ := MulEquiv.refl L) cur *
        hnnWordEval φK (MulEquiv.refl L) (k₀, (false, k₁) :: (true, k₂) :: rest) =
        j₁ g₀ * (j₂ g₁ * (HNNExtension.of ℓ₂ * hnnWordEval φK (MulEquiv.refl L) (k₂, rest))) := by
      simp only [hnnWordEval_cons, Bool.false_eq_true, ↓reduceIte, j₁, j₂, MonoidHom.comp_apply]
      set W := hnnWordEval φK (MulEquiv.refl L) (k₂, rest)
      have h0 : cur * φK k₀ = ι g₀ * ℓ₁ := by rw [hg₀]; simp [mul_assoc]
      have h1 : ℓ₁ * φK k₁ = ι g₁ * ℓ₂ := by rw [hg₁]; simp [mul_assoc]
      calc _ = HNNExtension.of (cur * φK k₀) * HNNExtension.t⁻¹ * HNNExtension.of (φK k₁) *
              HNNExtension.t * W := by rw [map_mul]; simp [mul_assoc]
        _ = HNNExtension.of (ι g₀) * (HNNExtension.of ℓ₁ * HNNExtension.t⁻¹) *
              HNNExtension.of (φK k₁) * HNNExtension.t * W := by rw [h0, map_mul]; simp [mul_assoc]
        _ = HNNExtension.of (ι g₀) * HNNExtension.t⁻¹ * HNNExtension.of (ι g₁) *
              (HNNExtension.of ℓ₂ * HNNExtension.t) * W := by
            rw [hℓ₁t]; simp only [mul_assoc]
            rw [← mul_assoc (HNNExtension.of ℓ₁), ← map_mul, h1, map_mul]; simp [mul_assoc]
        _ = _ := by rw [hℓ₂t]; simp [mul_assoc]
    rw [hrew]; exact mul_mem (Subgroup.mem_sup_left ⟨g₀, rfl⟩)
      (mul_mem (Subgroup.mem_sup_right ⟨g₁, rfl⟩) hih)

private def greedyStep {n : ℕ} (bGL : FreeGroup (Fin n) → Bool)
    (split : FreeGroup (Fin n) → FreeGroup (Fin n))
    (st : Bool × Bool × FreeGroup (Fin n) × FreeGroup (Fin n)) (p : Bool × FreeGroup (Fin n)) :
    Bool × Bool × FreeGroup (Fin n) × FreeGroup (Fin n) :=
  (st.1 && (p.1 == st.2.1) && bGL (st.2.2.1 * st.2.2.2), !st.2.1,
    split (st.2.2.1 * st.2.2.2), p.2)

private lemma greedyFold_iff {K : Type*} [Group K] {L R : Subgroup K} {n : ℕ}
    {φK : FreeGroup (Fin n) →* K} (bG bGL : FreeGroup (Fin n) → Bool)
    (split : FreeGroup (Fin n) → FreeGroup (Fin n)) (hbG : ∀ u, bG u = true ↔ φK u ∈ R)
    (hbGL : ∀ u, bGL u = true ↔ φK u ∈ (R : Set K) * (L : Set K))
    (ok exp : Bool) (cur prevK : FreeGroup (Fin n)) (l : List (Bool × FreeGroup (Fin n))) :
    ((l.foldl (greedyStep bGL split) (ok, exp, cur, prevK)).1 &&
      !(l.foldl (greedyStep bGL split) (ok, exp, cur, prevK)).2.1 &&
      bG ((l.foldl (greedyStep bGL split) (ok, exp, cur, prevK)).2.2.1 *
        (l.foldl (greedyStep bGL split) (ok, exp, cur, prevK)).2.2.2)) = true ↔
      ok = true ∧ greedyCheck L R φK split exp cur prevK l := by
  induction l generalizing ok exp cur prevK with
  | nil => simp [greedyCheck, hbG, and_assoc]
  | cons p rest ih => rcases p with ⟨b, k₁⟩; simp only [List.foldl_cons, greedyStep, greedyCheck]
                      rw [ih]; simp [Bool.and_eq_true, hbGL, and_assoc]

private lemma computable_bool_and {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ f a && g a :=
  (Computable.cond hf hg (Computable.const false)).of_eq fun a ↦ by cases f a <;> rfl

private lemma computable_bool_not {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : Computable fun a ↦ !f a :=
  (Computable.cond hf (Computable.const false) (Computable.const true)).of_eq fun a ↦ by
    cases f a <;> rfl

/-- In the reflexive HNN extension `K₁ = HNNExtension K L L (MulEquiv.refl L)` witnessing a
strongly benign subgroup `H ≤ G`, the double-copy subgroup `M = j₁.range ⊔ j₂.range` has decidable
membership in `K₁`. -/
theorem hasDecidableMem_doubleCopy {G K : Type*} [Group G] [Group K]
    {ι : G →* K} {L : Subgroup K} {H : Subgroup G} [Group.FG L]
    (hι : Function.Injective ι) (hinf : ι.range ⊓ L = H.map ι)
    (hL : Group.HasDecidableMem (L : Set K)) (hιr : Group.HasDecidableMem (ι.range : Set K))
    (hprod : Group.HasDecidableMem ((ι.range : Set K) * (L : Set K))) :
    let j₁ : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
    let j₂ : G →* HNNExtension K L L (MulEquiv.refl L) :=
      (MulAut.conj HNNExtension.t⁻¹).toMonoidHom.comp j₁
    Group.HasDecidableMem
      ((j₁.range ⊔ j₂.range : Subgroup (HNNExtension K L L (MulEquiv.refl L))) :
        Set (HNNExtension K L L (MulEquiv.refl L))) := by
  classical
  intro j₁ j₂; obtain ⟨n, φK, hφK, hL_comp⟩ := hL
  have hιr_comp := (Group.hasDecidableMem_iff_of_surjective hφK).mp hιr
  have hprod_comp := (Group.hasDecidableMem_iff_of_surjective hφK).mp hprod
  obtain ⟨red, hred_comp, hred_eval, hred_pf⟩ :=
    exists_computable_hnnReduce φK L L (MulEquiv.refl L) hL_comp hL_comp id id Computable.id
      Computable.id (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  obtain ⟨split, hsplit_comp, hsplit_spec⟩ := Group.exists_computable_factor_mul_fg hφK hιr hprod
  let bG : FreeGroup (Fin n) → Bool := fun u ↦ decide (φK u ∈ ι.range)
  let bGL : FreeGroup (Fin n) → Bool := fun u ↦ decide (φK u ∈ (ι.range : Set K) * (L : Set K))
  have hbG : Computable bG := computablePred_iff_computable_decide.mp hιr_comp
  have hbGL : Computable bGL := computablePred_iff_computable_decide.mp hprod_comp
  let St := Bool × Bool × FreeGroup (Fin n) × FreeGroup (Fin n)
  have hstep_c : Computable₂ (fun (_ : FreeGroup (Option (Fin n)))
      (q : St × (Bool × FreeGroup (Fin n))) ↦ greedyStep bGL split q.1 q.2) := by
    let s1 := Computable.fst.comp (Computable.snd (α := FreeGroup (Option (Fin n)))
      (β := St × (Bool × FreeGroup (Fin n))))
    let s2 := Computable.snd.comp (Computable.snd (α := FreeGroup (Option (Fin n)))
      (β := St × (Bool × FreeGroup (Fin n))))
    let ok_c := Computable.fst.comp s1; let exp_c := Computable.fst.comp (Computable.snd.comp s1)
    let cur_c := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp s1))
    let prev_c := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp s1))
    let b_c := Computable.fst.comp s2; let k1_c := Computable.snd.comp s2
    have hbeq : Computable fun x : FreeGroup (Option (Fin n)) ×
        St × (Bool × FreeGroup (Fin n)) ↦ (x.2.2.1 == x.2.1.2.1) :=
      (computablePred_iff_computable_decide.mp (b_c.computablePred_eq exp_c)).of_eq fun x ↦ by
        cases x.2.2.1 <;> cases x.2.1.2.1 <;> rfl
    have hmul_c := cur_c.mul prev_c
    exact (computable_bool_and (computable_bool_and ok_c hbeq) (hbGL.comp hmul_c)).pair
      ((computable_bool_not exp_c).pair ((hsplit_comp.comp hmul_c).pair k1_c))
  let foldRes : FreeGroup (Option (Fin n)) → St :=
    fun w ↦ (red w).2.foldl (greedyStep bGL split) (true, false, 1, (red w).1)
  have hfold_c : Computable foldRes := Computable.list_foldl (Computable.snd.comp hred_comp)
    ((Computable.const true).pair ((Computable.const false).pair
      ((Computable.const (1 : FreeGroup (Fin n))).pair (Computable.fst.comp hred_comp)))) hstep_c
  let test : FreeGroup (Option (Fin n)) → Bool := fun w ↦
    let res := foldRes w; res.1 && !res.2.1 && bG (res.2.2.1 * res.2.2.2)
  have htest_c : Computable test :=
    computable_bool_and (computable_bool_and (Computable.fst.comp hfold_c)
      (computable_bool_not (Computable.fst.comp (Computable.snd.comp hfold_c))))
    (hbG.comp ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hfold_c))).mul
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hfold_c)))))
  have hcomm := doubleCopy_hcomm hinf
  have hφK_copy := hφK; choose pre hpre using hφK_copy
  have hcorrect : ∀ w : FreeGroup (Option (Fin n)),
      test w = true ↔ hnnWordHom φK (MulEquiv.refl L) w ∈ j₁.range ⊔ j₂.range := fun w ↦ by
    have hgr := greedyFold_iff (L := L) (R := ι.range) (φK := φK) bG bGL split
      (fun u ↦ by simp only [bG, decide_eq_true_eq])
      (fun u ↦ by simp only [bGL, decide_eq_true_eq]) true false 1 (red w).1 (red w).2
    rw [show (test w = true) ↔ _ from hgr, eq_self_iff_true, true_and,
      greedyCheck_iff hsplit_spec false 1 (red w).1 (by simp) (red w).2, ← hred_eval w]
    refine ⟨fun ⟨halt, hch⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · have hm := mem_doubleCopy_of_altSigns_and_hasFactorChain (ι := ι) 1 (red w).1 (red w).2 halt
        (map_one φK ▸ hch); rwa [map_one, one_mul] at hm
    · obtain ⟨x, hx⟩ : hnnWordEval φK (MulEquiv.refl L) (red w) ∈
          (AmalgProd.lift j₁ j₂ hcomm).range := (range_amalgProd_lift hcomm) ▸ hmem
      obtain ⟨h, al, hal_red, rfl⟩ := AmalgProd.exists_base_mul_alternatingReduced
        Subtype.val_injective Subtype.val_injective x
      let dw := buildDoubleWord pre ι (ι h) al
      obtain ⟨hpf_d, _⟩ := buildDoubleWord_pinchFree hpre hι hinf (ι h) al hal_red
      obtain ⟨hd₀, hld_R, r, hr⟩ := buildDoubleWord_mem_and_signs hpre ι ⟨h, rfl⟩ al
      have heval_eq : hnnWordEval φK (MulEquiv.refl L) (1 * (red w).1, (red w).2) =
          hnnWordEval φK (MulEquiv.refl L) (dw.1, dw.2) := by
        rw [one_mul, Prod.mk.eta, Prod.mk.eta, ← hx, map_mul, AmalgProd.lift_inl]
        exact (buildDoubleWord_eval hpre (L := L) (H := H)
          (fun a ha ↦ DFunLike.congr_fun hcomm ⟨a, ha⟩) (ι h) al).symm
      obtain ⟨hfst_eq, hch⟩ := hasFactorChain_of_eval_eq hφK 1 (red w).1 (by simp) (red w).2
        (hred_pf w) dw.1 hd₀ dw.2 hld_R hpf_d heval_eq
      exact ⟨(altSigns_iff_replicate _).mpr ⟨r, hfst_eq.trans hr⟩, hch⟩
  exact (Group.hasDecidableMem_iff_of_surjective
    (hnnWordHom_surjective φK (MulEquiv.refl L) hφK)).mpr <|
      (Computable.computablePred (p := fun w ↦ test w = true)
        (htest_c.of_eq fun _ ↦ by simp)).of_eq hcorrect

end DoubleCopy

/-! ### 3. Center of a Nontrivial Free Product -/

section CenterCoprod

private noncomputable def coprodEquivAmalgPUnit (A : Type u) (B : Type v) [Group A] [Group B] :
    (A ∗ B) ≃* AmalgProd (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B) :=
  let toA := Monoid.Coprod.lift (AmalgProd.inl (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B))
    (AmalgProd.inr 1 1)
  let ofA := AmalgProd.lift (f₁ := (1 : PUnit.{1} →* A)) (f₂ := (1 : PUnit.{1} →* B))
    Monoid.Coprod.inl Monoid.Coprod.inr (by ext; simp)
  { toFun := toA, invFun := ofA, map_mul' := map_mul toA
    left_inv := DFunLike.congr_fun
      (Monoid.Coprod.hom_ext (f := ofA.comp toA) (g := MonoidHom.id _)
        (by ext; simp [toA, ofA]) (by ext; simp [toA, ofA]))
    right_inv := DFunLike.congr_fun
      (AmalgProd.hom_ext (φ := toA.comp ofA) (ψ := MonoidHom.id _)
        (by ext; simp [toA, ofA]) (by ext; simp [toA, ofA])) }

private lemma not_center_amalgPUnit_of_head_inl {A : Type u} {B : Type v} [Group A] [Group B]
    {b : B} (hb : b ≠ 1) {a₁ : A} {tl : List (A ⊕ B)}
    (hred : AmalgProd.IsAlternatingReduced (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B)
      (Sum.inl a₁ :: tl))
    (hx : AmalgProd.eval (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B) (Sum.inl a₁ :: tl) ∈
      Subgroup.center (AmalgProd (1 : PUnit.{1} →* A) (1 : PUnit.{1} →* B))) : False := by
  let f₁ : PUnit.{1} →* A := 1; let f₂ : PUnit.{1} →* B := 1
  have hf₁ := Function.injective_of_subsingleton f₁; have hf₂ :=
    Function.injective_of_subsingleton f₂
  have hb_not : b ∉ f₂.range := by simp [f₂, hb]
  have hLHS_red : AmalgProd.IsAlternatingReduced f₁ f₂ (Sum.inr b :: Sum.inl a₁ :: tl) :=
    ⟨List.isChain_cons_cons.mpr ⟨by simp, hred.1⟩,
      fun s hs ↦ (List.mem_cons.mp hs).elim (· ▸ hb_not) (hred.2 s)⟩
  have hcomm_b : AmalgProd.eval f₁ f₂ (Sum.inr b :: Sum.inl a₁ :: tl) =
      AmalgProd.eval f₁ f₂ (Sum.inl a₁ :: tl) * AmalgProd.eval f₁ f₂ [Sum.inr b] := by
    simpa [AmalgProd.eval_cons, AmalgProd.eval_nil] using
      Subgroup.mem_center_iff.mp hx (AmalgProd.inr f₁ f₂ b)
  set l := (Sum.inl a₁ :: tl : List (A ⊕ B))
  have hlne : l ≠ [] := List.cons_ne_nil (Sum.inl a₁) tl
  have hl_eq : l = l.dropLast ++ [l.getLast hlne] := (List.dropLast_append_getLast hlne).symm
  cases hlast : l.getLast hlne with
  | inl a₂ =>
    have hRHS_red : AmalgProd.IsAlternatingReduced f₁ f₂ (l ++ [Sum.inr b]) :=
      ⟨List.isChain_append.mpr ⟨hred.1, List.isChain_singleton _, fun x hx' y hy' ↦ by
        rw [show l.getLast? = some (Sum.inl a₂) by rw [hl_eq, hlast]; simp] at hx'
        simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx' hy'
        subst hx' hy'; simp⟩,
       fun s hs ↦ (List.mem_append.mp hs).elim (hred.2 s)
         (fun h ↦ by simp only [List.mem_singleton] at h; subst h; exact hb_not)⟩
    obtain ⟨_, hside, _⟩ := AmalgProd.alternatingReduced_unique hf₁ hf₂ (h₁ := ()) (h₂ := ())
      hLHS_red hRHS_red (by simpa [f₁] using hcomm_b)
    have h0 := hside ⟨0, by simp⟩; simp [l] at h0
  | inr b₂ =>
    have hmid_red : AmalgProd.IsAlternatingReduced f₁ f₂ l.dropLast := by
      rw [hl_eq] at hred
      exact ⟨(List.isChain_append.mp hred.1).1, fun s hs ↦ hred.2 s (List.mem_append_left _ hs)⟩
    have hRHS : ∃ l', AmalgProd.IsAlternatingReduced f₁ f₂ l' ∧ l'.length ≤ l.length ∧
        AmalgProd.eval f₁ f₂ l * AmalgProd.eval f₁ f₂ [Sum.inr b] = AmalgProd.eval f₁ f₂ l' := by
      by_cases h1 : b₂ * b = 1
      · refine ⟨l.dropLast, hmid_red, by simp, ?_⟩
        conv_lhs => rw [hl_eq, hlast, AmalgProd.eval_append]
        simp [mul_assoc, ← map_mul, h1]
      · refine ⟨l.dropLast ++ [Sum.inr (b₂ * b)], ⟨?_, ?_⟩, by rw [hl_eq]; simp, ?_⟩
        · rw [hl_eq, hlast] at hred
          refine List.isChain_append.mpr ⟨hmid_red.1, List.isChain_singleton _,
            fun x hx' y hy' ↦ by
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy'; subst hy'
              exact (List.isChain_append.mp hred.1).2.2 x hx' (Sum.inr b₂) (by simp)⟩
        · exact fun s hs ↦ (List.mem_append.mp hs).elim (hmid_red.2 s)
            (fun h ↦ by simp only [List.mem_singleton] at h; subst h; simp [f₂, h1])
        · conv_lhs => rw [hl_eq, hlast, AmalgProd.eval_append]
          rw [AmalgProd.eval_append]
          simp [mul_assoc, ← map_mul]
    obtain ⟨l', hl'_red, hl'_len, hl'_eq⟩ := hRHS; rw [hl'_eq] at hcomm_b
    obtain ⟨hlen, _, _⟩ := AmalgProd.alternatingReduced_unique hf₁ hf₂ (h₁ := ()) (h₂ := ())
      hLHS_red hl'_red (by simpa [f₁] using hcomm_b)
    simp only [List.length_cons] at hlen; omega

/-- The free product `A ∗ B` of two nontrivial groups has trivial center. -/
theorem center_coprod_eq_bot {A : Type u} {B : Type v} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : Subgroup.center (A ∗ B) = ⊥ := by
  let f₁ : PUnit.{1} →* A := 1; let f₂ : PUnit.{1} →* B := 1
  obtain ⟨a, ha⟩ := exists_ne (1 : A); obtain ⟨b, hb⟩ := exists_ne (1 : B)
  let e := coprodEquivAmalgPUnit A B; rw [eq_bot_iff]; intro z hz
  have hx : e z ∈ Subgroup.center (AmalgProd f₁ f₂) := Subgroup.mem_center_iff.mpr fun y ↦ by
    simpa using congrArg e (Subgroup.mem_center_iff.mp hz (e.symm y))
  obtain ⟨_, l, hred, heq⟩ := AmalgProd.exists_base_mul_alternatingReduced
    (Function.injective_of_subsingleton f₁) (Function.injective_of_subsingleton f₂) (e z)
  have heq' : AmalgProd.eval f₁ f₂ l = e z := by simpa [f₁] using heq
  cases l with
  | nil => exact e.injective (by simpa using heq'.symm)
  | cons hd tl => cases hd with
    | inl _ => exact (not_center_amalgPUnit_of_head_inl hb hred (heq' ▸ hx)).elim
    | inr b₁ =>
      exfalso; let sw := AmalgProd.swap f₁ f₂
      have hredS : AmalgProd.IsAlternatingReduced f₂ f₁ (Sum.inl b₁ :: tl.map Sum.swap) :=
        ⟨by simpa using List.isChain_map_of_isChain (R := fun x y : A ⊕ B ↦ x.isLeft ≠ y.isLeft)
              (S := fun x y : B ⊕ A ↦ x.isLeft ≠ y.isLeft) Sum.swap
              (fun x y h ↦ by cases x <;> cases y <;> simp_all) hred.1,
         fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ hred.2 _ (List.mem_cons_self ..))
           (fun h ↦ by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
                       cases y <;> exact hred.2 _ (List.mem_cons_of_mem _ hy))⟩
      have hsw : ∀ xs : List (A ⊕ B), sw (AmalgProd.eval f₁ f₂ xs) =
          AmalgProd.eval f₂ f₁ (xs.map Sum.swap) := fun xs ↦ by
        induction xs with | nil => simp | cons u _ ih => cases u <;> simp [sw, ih]
      have hxS : AmalgProd.eval f₂ f₁ (Sum.inl b₁ :: tl.map Sum.swap) ∈
          Subgroup.center (AmalgProd f₂ f₁) := Subgroup.mem_center_iff.mpr fun y ↦ by
        have hsw' : sw (AmalgProd.eval f₁ f₂ (Sum.inr b₁ :: tl)) =
            AmalgProd.eval f₂ f₁ (Sum.inl b₁ :: tl.map Sum.swap) := by
          simpa using hsw (Sum.inr b₁ :: tl)
        rw [← hsw', heq']
        simpa using congrArg sw (Subgroup.mem_center_iff.mp hx (sw.symm y))
      exact not_center_amalgPUnit_of_head_inl ha hredS hxS

end CenterCoprod

end PaperLib.ClaphamEmbedding

end
