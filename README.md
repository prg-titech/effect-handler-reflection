# Reflection/ 

Reflection between DS and CPS calculi

## Language definitions

- `DS.agda`: DS language
- `DSK.agda`: DSKernel language
- `CPS.agda`: CPS language

## Translations

- DS - DSKernel
  - `DS-DSK.agda`: DS -> DSKernel translation
  - `DSK-DS.agda`: DSKernel -> DS embedding
- DSKernel - CPS
  - `DSK-CPS.agda`: DSKernel -> CPS translation
  - `CPS-DSK.agda`: CPS -> DSKernel translation
- DS - CPS
  - `DS-CPS.agda`: DS -> CPS translation
  - `CPS-DS.agda`: CPS -> DS translation

## Proofs

- `Extensionality.agda`: axiom of function extensionality

### DS-DSK/

Reflection between DS and DSKernel languages

- `RightInverse.agda`
- `LeftPostInverse.agda`
- `Soundness.agda`
- `Completeness.agda`

### DSK-CPS/

Order Isomorphism between DSKernel and CPS languages

- `RightInverse.agda`
- `LeftInverse.agda`
- `Soundness.agda`
- `Completeness.agda`

### DS-CPS/

Reflection between DS and CPS languages

- `RightInverse.agda`
- `LeftPostInverse.agda`
- `Soundness.agda`
- `Completeness.agda`


# Order-isomorphism/

Single-step order isomorphism between DSKernel and CPS calculi

## Language definitions

- `DS.agda`: DSKernel language
- `CPS.agda`: CPS language

## Translations

- `DS-CPS.agda`: DSKernel -> CPS translation
- `CPS-DS.agda`: CPS -> DSKernel translation

## Proofs

- `Extensionality.agda`: axiom of function extensionality

- `RightInverse.agda`
- `LeftInverse.agda`
- `Soundness.agda`
- `Completeness.agda`

