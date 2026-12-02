module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace Arxiv260726687

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

universe u

/-- A nonempty finite symmetric completely looped `X`-decorated target graph. -/
structure Target (X : Type u) where
  sizePred : ℕ
  label : Fin (sizePred + 1) → Fin (sizePred + 1) → X
  symm : ∀ i j, label i j = label j i

/-- A finite simple undirected `X^*`-decorated test graph, with each edge oriented `e.1 < e.2`. -/
structure Test (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  size : ℕ
  edges : Finset (Fin size × Fin size)
  ordered : ∀ e ∈ edges, e.1 < e.2
  label : Fin size × Fin size → X →L[ℝ] ℝ

section Defs

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Homomorphism density `t(F, G)` of an `X^*`-decorated test graph `F` in `G`. -/
noncomputable def density (F : Test X) (G : Target X) : ℝ :=
  (∑ φ : Fin F.size → Fin (G.sizePred + 1), ∏ e ∈ F.edges, F.label e (G.label (φ e.1) (φ e.2))) /
    ((G.sizePred + 1 : ℕ) : ℝ) ^ F.size

/-- Unnormalized `p`-th norm moment `‖G‖_p^p` of an `X`-decorated target graph `G`. -/
noncomputable def moment (p : ℝ) (G : Target X) : ℝ :=
  (∑ i, ∑ j, ‖G.label i j‖ ^ p) / ((G.sizePred + 1 : ℕ) : ℝ) ^ 2

/-- Homomorphism density `t(F, W)` of `F` in a measurable kernel `W : [0, 1]^2 → X`. -/
noncomputable def graphonDensity (F : Test X) (W : unitInterval × unitInterval → X) : ℝ :=
  ∫ x : Fin F.size → unitInterval, ∏ e ∈ F.edges, F.label e (W (x e.1, x e.2))

/-- An `X`-valued Bochner graphon in `⋂_{1 ≤ p < ∞} L^p([0, 1]^2; X)`. -/
def IsGraphon (W : unitInterval × unitInterval → X) : Prop := AEStronglyMeasurable W volume ∧
    (∀ᵐ z ∂volume, W z = W (z.2, z.1)) ∧
    ∀ p : ℝ, 1 ≤ p → MemLp W (ENNReal.ofReal p) volume

/-- The unbounded graphon representation property for a real Banach space `X` (Otsuka Def. 2.2). -/
def Represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ G : ℕ → Target X, (∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∀ n, moment p (G n) ≤ C) →
    (∀ F : Test X, ∃ a : ℝ, Tendsto (fun n => density F (G n)) atTop (𝓝 a)) →
    ∃ W : unitInterval × unitInterval → X, IsGraphon W ∧
      ∀ F : Test X, Tendsto (fun n => density F (G n)) atTop (𝓝 (graphonDensity F W))

/-- Weak sequential completeness of a real normed space `X`. -/
def WeaklySeqComplete (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : ℕ → X, (∀ f : X →L[ℝ] ℝ, CauchySeq (fun n => f (x n))) →
    ∃ x₀ : X, ∀ f : X →L[ℝ] ℝ, Tendsto (fun n => f (x n)) atTop (𝓝 (f x₀))

/-- The Radon-Nikodym property for `X`, expressed via Riesz representability of bounded linear
operators `L^1([0, 1]) →L[ℝ] X` (Diestel-Uhl, Theorem III.1.5 and Corollary V.3.8). -/
def HasRNP (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ T : Lp ℝ 1 (volume : Measure unitInterval) →L[ℝ] X, ∃ g : unitInterval → X, MemLp g ⊤ volume ∧
      ∀ f : Lp ℝ 1 (volume : Measure unitInterval), T f = ∫ x, f x • g x

end Defs

/-- Sufficiency of weak sequential completeness and the Radon-Nikodym property for the unbounded
graphon representation property on every real Banach space `X : Type u`. -/
theorem represents_of_wsc_of_hasRNP (X : Type u) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X]
    (hwsc : WeaklySeqComplete X) (hrnp : HasRNP X) :
    Represents X := by
  sorry

/-- Necessity of weak sequential completeness for the graphon representation property
(after Otsuka, `arXiv:2607.26687`, Proposition 3.1). -/
theorem wsc_of_represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrep : Represents X) :
    WeaklySeqComplete X := by
  sorry

/-- Necessity of the Radon-Nikodym property for the graphon representation property
(after Otsuka, `arXiv:2607.26687`, Theorems 3.2 and 3.3 and Corollary 3.9). -/
theorem hasRNP_of_represents (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hrep : Represents X) :
    HasRNP X := by
  sorry

/-- Complete characterization of the unbounded graphon representation property for real Banach
spaces in every universe `u`. -/
theorem represents_iff (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] :
    Represents X ↔ WeaklySeqComplete X ∧ HasRNP X := by
  sorry

/-- Negative resolution of Otsuka's existence question (`arXiv:2607.26687`, Section 4.3,
Remark 4.6). -/
theorem arxiv_2607_26687 :
    ¬ ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
        WeaklySeqComplete X ∧ HasRNP X ∧ ¬ Represents X := by
  sorry

end Arxiv260726687

end
