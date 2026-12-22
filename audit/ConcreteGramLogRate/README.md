# Auditoria de ConcreteGramLogRate.lean — 7c86ce7

Escopo: reprodução da rota de Gram, não prova da cota logarítmica. O enunciado e a obrigação da cota permanecem inalterados. A reprodução encontrou três defeitos formais no módulo histórico: escopo de `logMajorant`; declaração como `theorem` de um objeto com tipo `Type`; e tentativa de eliminar um existencial de `Prop` diretamente para `Type`. Foram corrigidos qualificando o nome, usando `noncomputable def` e extraindo K com `Classical.choose` a partir da mesma hipótese existente. Não foi introduzido axioma novo. Fixados Lean 4.19.0 e Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Restaurados [ChiNorm.lean](https://github.com/ShantiDraconis/atk-riemann-public/blob/fe83a2cc3b1106a0f0851c8844ef2e0bf25e29db/branches/m-core-riemann/open-math_rh-gap-20261004/lean/MCore/RH/R0/ChiNorm.lean) e [GramTerminalLink.lean](https://github.com/ShantiDraconis/atk-riemann-public/blob/fe83a2cc3b1106a0f0851c8844ef2e0bf25e29db/branches/m-core-riemann/atk_rh-material-recovery-20261007/lean/MCore/RH/R0/GramTerminalLink.lean) do arquivo histórico. O manifesto foi completado com as revisões transitivas do manifesto da própria Mathlib fixada, sem atualizar a revisão direta.

## Hipóteses e dados de todo o módulo

- O modelo concreto é o espaço real L² com as funções fracionárias de Báez–Duarte e alvo chi. O espaço finito usa os primeiros N geradores; sua projeção é ortogonal. A normalização ‖chi‖²=1 é provada em ChiNorm, não postulada.
- A estrutura ConcreteGramLogRate recebe K≥0, os coeficientes e duas propriedades: as equações normais e a desigualdade para todo N. Na direção certificado → cota, as duas propriedades são campos da premissa. Na direção contrária, a normalidade e a energia ótima são derivadas de uma projeção, usando escolha clássica. Não é preciso postular Gram invertível nem uma fórmula computável para os coeficientes.
- O passo de convergência do majorante é um teorema auxiliar. A convergência do majorante não estabelece a comparação de D_N com ele.
- Na direção cota → certificado, `hDN` é literalmente a comparação uniforme recebida. Remover `exact hDN N` sem provar a comparação não alteraria a lacuna. O terminal interno deste repositório histórico é a anulação do limite de D_N; um transporte para RH tem de usar o critério clássico no modelo correto.

## Cotas e fronteira

D_N é o quadrado do resíduo ótimo de projeção. O valor em N=0 é 1. Para cada N o vetor nulo é candidato e dá D_N≤1. Assim qualquer K que satisfaça a cota para todo N deve satisfazer K≥log 2.

Para qualquer ponto de corte N₀, uma prova da estimativa D_N≤K/log(N+2) para N≥N₀ se estende a todo N com a escolha explícita K'=max{K, log(N₀+2)}. De fato, se N<N₀, D_N≤1 e log(N+2)≤log(N₀+2)≤K'; na cauda basta aumentar K. Isso descarrega todo o prefixo finito, mas não demonstra que algum K funcione na cauda.

A única obrigação quantitativa central permanece a existência de K≥0, uniforme em N, para o D_N genuíno. Equivalentemente: a sequência log(N+2)·D_N é limitada superiormente. A equivalência de Gram, o vetor ótimo e a prova da anulação do limite a partir de uma majorante só transportam essa obrigação. A integração externa de RH fornece a convergência qualitativa no M-Core; não fornece, por si, esta taxa. [Bettin–Conrey–Farmer](https://arxiv.org/abs/1211.5191) obtêm a taxa para seu candidato sob RH e uma hipótese adicional sobre a derivada da zeta nos zeros.

## Reprodução

```sh
export XDG_CACHE_HOME="$PWD/.cache-local"
lake exe cache get Mathlib
lake build MCore.RH.R0.ConcreteGramLogRate
lake build MCore.RH.R0.ConcreteGramFinitePrefix
```

Os logs de `#print axioms` auditam as dependências transitivas das declarações nomeadas. Não são um certificado de RH.
