{-# OPTIONS --safe --without-K #-}
module NTT.Composition {A : Set} where
open import Relation.Binary.PropositionalEquality using (_≡_; trans; cong)
compose3 : (f₁ f₂ f₃ g₁ g₂ g₃ : A → A) →
  ((x : A) → f₁ x ≡ g₁ x) → ((x : A) → f₂ x ≡ g₂ x) → ((x : A) → f₃ x ≡ g₃ x) →
  (x : A) → f₃ (f₂ (f₁ x)) ≡ g₃ (g₂ (g₁ x))
compose3 f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ x =
  trans (cong (λ y → f₃ (f₂ y)) (h₁ x))
    (trans (cong f₃ (h₂ (g₁ x))) (h₃ (g₂ (g₁ x))))

compose7 : (f1 f2 f3 f4 f5 f6 f7 g1 g2 g3 g4 g5 g6 g7 : A → A) →
  ((x : A) → f1 x ≡ g1 x) →
  ((x : A) → f2 x ≡ g2 x) →
  ((x : A) → f3 x ≡ g3 x) →
  ((x : A) → f4 x ≡ g4 x) →
  ((x : A) → f5 x ≡ g5 x) →
  ((x : A) → f6 x ≡ g6 x) →
  ((x : A) → f7 x ≡ g7 x) →
  (x : A) → f7 (f6 (f5 (f4 (f3 (f2 (f1 (x))))))) ≡ g7 (g6 (g5 (g4 (g3 (g2 (g1 (x)))))))
compose7 f1 f2 f3 f4 f5 f6 f7 g1 g2 g3 g4 g5 g6 g7 h1 h2 h3 h4 h5 h6 h7 x =
  trans (cong (λ y → f7 (f6 (f5 (f4 (f3 (f2 (y))))))) (h1 (x)))
    (trans (cong (λ y → f7 (f6 (f5 (f4 (f3 (y)))))) (h2 (g1 (x))))
    (trans (cong (λ y → f7 (f6 (f5 (f4 (y))))) (h3 (g2 (g1 (x)))))
    (trans (cong (λ y → f7 (f6 (f5 (y)))) (h4 (g3 (g2 (g1 (x))))))
    (trans (cong (λ y → f7 (f6 (y))) (h5 (g4 (g3 (g2 (g1 (x)))))))
    (trans (cong (λ y → f7 (y)) (h6 (g5 (g4 (g3 (g2 (g1 (x))))))))
    ((h7 (g6 (g5 (g4 (g3 (g2 (g1 (x))))))))))))))
