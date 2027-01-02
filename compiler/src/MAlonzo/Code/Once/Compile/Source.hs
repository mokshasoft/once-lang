{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Compile.Source where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.Context
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.IRTy
import qualified MAlonzo.Code.Once.Optimize
import qualified MAlonzo.Code.Once.Spec.Context
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Surface.Elaborate
import qualified MAlonzo.Code.Once.Surface.Syntax

-- Once.Compile.Source.Src
d_Src_8 a0 = ()
data T_Src_8
  = C_src_40 Integer MAlonzo.Code.Once.Spec.Context.T_Ctx_8
             MAlonzo.Code.Once.Spec.Context.T_Usage_34
             MAlonzo.Code.Once.IR.T_AllocMode_4 Bool
             MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
-- Once.Compile.Source.Src.n
d_n_26 :: T_Src_8 -> Integer
d_n_26 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.Src.Γ
d_Γ_28 :: T_Src_8 -> MAlonzo.Code.Once.Spec.Context.T_Ctx_8
d_Γ_28 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.Src.Ψ
d_Ψ_30 :: T_Src_8 -> MAlonzo.Code.Once.Spec.Context.T_Usage_34
d_Ψ_30 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.Src.δ
d_δ_32 ::
  T_Src_8 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_δ_32 = erased
-- Once.Compile.Source.Src.am
d_am_34 :: T_Src_8 -> MAlonzo.Code.Once.IR.T_AllocMode_4
d_am_34 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.Src.opt
d_opt_36 :: T_Src_8 -> Bool
d_opt_36 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.Src.expr
d_expr_38 :: T_Src_8 -> MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_expr_38 v0
  = case coe v0 of
      C_src_40 v1 v2 v3 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.srcIR
d_srcIR_44 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_Src_8 -> MAlonzo.Code.Once.IR.T_IR_16
d_srcIR_44 v0 v1
  = case coe v1 of
      C_src_40 v2 v3 v4 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v7)
             (coe
                MAlonzo.Code.Once.Optimize.d_optimize_1848
                (MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                   (coe (0 :: Integer))
                   (coe
                      MAlonzo.Code.Once.Context.du_'10214'_'10215''7580'_14 (coe v3)))
                (MAlonzo.Code.Once.IRTy.d_'8970'_'8971'_56
                   (coe (0 :: Integer)) (coe v0))
                (coe
                   MAlonzo.Code.Once.Surface.Elaborate.du_elaborateFull_934
                   (coe (0 :: Integer)) (coe v2) (coe v3) (coe v4) (coe v0) (coe v8)))
             (coe
                MAlonzo.Code.Once.Surface.Elaborate.du_elaborateFull_934
                (coe (0 :: Integer)) (coe v2) (coe v3) (coe v4) (coe v0) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.CompiledSrc
d_CompiledSrc_58 = ()
data T_CompiledSrc_58
  = C_mkCompiledSrc_72 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 T_Src_8
-- Once.Compile.Source.CompiledSrc.csName
d_csName_66 ::
  T_CompiledSrc_58 -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_csName_66 v0
  = case coe v0 of
      C_mkCompiledSrc_72 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.CompiledSrc.csType
d_csType_68 ::
  T_CompiledSrc_58 -> MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_csType_68 v0
  = case coe v0 of
      C_mkCompiledSrc_72 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Compile.Source.CompiledSrc.csSrc
d_csSrc_70 :: T_CompiledSrc_58 -> T_Src_8
d_csSrc_70 v0
  = case coe v0 of
      C_mkCompiledSrc_72 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
