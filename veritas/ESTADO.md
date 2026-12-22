# Estado Veritas — ShantiDraconis/m-core-riemann

Calculado por `veritas/veritas_estado.py` a partir de `veritas/hipoteses.json`, `veritas/regras.json` e da varredura dos arquivos `.lean`. **Não edite à mão: rode o script.**

Cada linha é um vetor (pró, contra) em %. V = verdadeiro, F = falso, C = coexistente (erro), N = nada (falta de evidência); V + F + C + N = 100. O percentual mede **certificação**, não probabilidade de ser verdade: só prova no kernel com registro de compilação dá 100. Nada aqui remove hipótese; uma hipótese só sai quando há prova.

Sem axioma nem sorry nos arquivos .lean (varredura). Os itens vêm de GATE_LEDGER.json e FRONTIER.yaml.

## Resumo

- itens: 6 (0 só da varredura, sem evidência registrada)
- VERDADEIRO (booleano): 2
- nada: 2
- verdadeiro parcial: 2

## Itens

| id | tipo | V | F | C | N | classe | cota / forma corrigida | remoção |
|---|---|---|---|---|---|---|---|---|
| `R01_VanishingUpperBound` | teorema no kernel (congelado) | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `equivalencia_FiniteSpan` | teorema no kernel (congelado) | 100 | 0 | 0 | 0 | VERDADEIRO (booleano) |  |  |
| `FiniteSpanApproximatesChi_concreto` | habitante aberto | 50 | 0 | 0 | 50 | verdadeiro parcial |  | reproduzir o build do portão RH em CI (sobe para 100); rota independente: OPEN_MATH |
| `DNToZero` | produtor (O1m) | 50 | 0 | 0 | 50 | verdadeiro parcial |  |  |
| `RH-SIGNATURE-ADAPTER` | ponte (FRONTIER.yaml) | 0 | 0 | 0 | 100 | nada |  | sem enunciado registrado além do nome; precisa de enunciado em Lean |
| `RH-BOUNDARY-SEMANTICS` | ponte (FRONTIER.yaml) | 0 | 0 | 0 | 100 | nada |  | sem enunciado registrado além do nome; precisa de enunciado em Lean |

## Evidências

### `R01_VanishingUpperBound`

Enunciado: VanishingUpperBound → DNToZero ∧ DNLimit = 0

- pro 100 (prova_kernel_ci): GATE_LEDGER.json: GREEN_FROZEN_REUSED, frozen/vanishing-upper-bound-green-5c66f8dc

### `equivalencia_FiniteSpan`

Enunciado: FiniteSpanApproximatesChi ⟺ DNLimit = 0

- pro 100 (prova_kernel_ci): finiteSpanApproximatesChi_iff_DNLimit_eq_zero, frozen/nb-zero-limit-density-equivalence-green-d6a291b4

### `FiniteSpanApproximatesChi_concreto`

Enunciado: FiniteSpanApproximatesChi concreteGeneratorFamily

- pro 50 (prova_kernel_local): via RH externa: M-Core atk-kernel/audits/rh_portao_certificado.json (lsernau/grh-lean@72fead1, Lean 4.35.0, 9898 jobs, 0 erros, build local de 2 CPUs, não reproduzido em CI) e rh_iff_DN

### `DNToZero`

Enunciado: Tendsto DN atTop (nhds 0)

Depende de (∧): `equivalencia_FiniteSpan`, `FiniteSpanApproximatesChi_concreto`; vetor próprio (100, 0) → vetor da cadeia (50, 0)

- pro 100 (prova_kernel_ci): equivalência congelada

## Regras

| evidência | grau | significado |
|---|---|---|
| `prova_kernel_ci` | 100 | prova aceita pelo kernel do Lean, com registro de compilação (CI ou certificado do portão), só axiomas padrão |
| `prova_kernel_local` | 50 | prova aceita pelo kernel só em build local, ainda não reproduzida |
| `prova_explicita_nao_compilada` | 50 | termo de prova escrito, sem sorry, que ainda não passou pelo kernel |
| `teorema_mathlib` | 50 | o enunciado (ou um equivalente direto) já é teorema da Mathlib, mas não está ligado aqui |
| `literatura` | 50 | resultado publicado e aceito, não formalizado |
| `verificacao_intervalar` | 50 | verificação numérica rigorosa (aritmética intervalar) fora do kernel; vale só até a cota |
| `contraexemplo_explicito` | 50 | contraexemplo concreto escrito, ainda não checado no kernel |
| `contraexemplo_kernel` | 100 | refutação aceita pelo kernel com registro de compilação |
| `inconsistencia_explicita` | 50 | derivação de False a partir dos axiomas do arquivo, escrita e não checada no kernel; a teoria do arquivo fica coexistente |
| `argumento_escrito` | 50 | argumento matemático completo escrito em prosa, não formalizado |
| `contraexemplo_kernel_local` | 50 | refutação aceita pelo kernel só em build local, ainda não reproduzida em CI |
| `inconsistencia_kernel_local` | 50 | derivação de False aceita pelo kernel só em build local; a teoria do arquivo fica coexistente |
| `nenhuma` | 0 | sem evidência registrada |
