#!/bin/zsh
# usage: check.sh File.lean  — compile against Mathlib + HubLean + built OAI oleans
cd ~/tensor_geom/HubLean/Result3
LP=$(cd ~/tensor_geom/HubLean && lake env printenv LEAN_PATH)
LEAN_PATH=$LP:$HOME/tensor_geom/oai_build/out LEAN_NUM_THREADS=2 nice -n 10 ~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean -DautoImplicit=false "$@"
