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

module MAlonzo.Code.Once.Arith.Machine.ThreeAddr where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch
d_ThreeAddrArch_8 = ()
data T_ThreeAddrArch_8
  = C_constructor_58 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> Integer -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     AgdaAny AgdaAny Integer
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Reg
d_Reg_34 :: T_ThreeAddrArch_8 -> ()
d_Reg_34 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Ins
d_Ins_36 :: T_ThreeAddrArch_8 -> ()
d_Ins_36 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.eqR
d_eqR_38 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_38 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addR
d_addR_40 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_40 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subR
d_subR_42 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_42 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addN
d_addN_44 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_44 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subN
d_subN_46 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_46 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.liN
d_liN_48 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_48 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.mvR
d_mvR_50 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_50 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.trapI
d_trapI_52 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_52 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.spare
d_spare_54 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_54 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.imm-bound
d_imm'45'bound_56 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_56 v0
  = case coe v0 of
      C_constructor_58 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Ins
d_Ins_66 :: T_ThreeAddrArch_8 -> ()
d_Ins_66 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Reg
d_Reg_68 :: T_ThreeAddrArch_8 -> ()
d_Reg_68 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addN
d_addN_70 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_70 v0 = coe d_addN_44 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addR
d_addR_72 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_72 v0 = coe d_addR_40 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.eqR
d_eqR_74 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_74 v0 = coe d_eqR_38 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.imm-bound
d_imm'45'bound_76 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_76 v0 = coe d_imm'45'bound_56 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.liN
d_liN_78 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_78 v0 = coe d_liN_48 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.mvR
d_mvR_80 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_80 v0 = coe d_mvR_50 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.spare
d_spare_82 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_82 v0 = coe d_spare_54 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subN
d_subN_84 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_84 v0 = coe d_subN_46 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subR
d_subR_86 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_86 v0 = coe d_subR_42 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.trapI
d_trapI_88 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_88 v0 = coe d_trapI_52 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.nth
d_nth_90 :: T_ThreeAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_90 v0 v1 v2
  = case coe v1 of
      [] -> coe d_spare_54 (coe v0)
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_90 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsL
d_readsL_104 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 -> Bool
d_readsL_104 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v4
        -> coe d_eqR_38 v0 (d_nth_90 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsR
d_readsR_118 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_118 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_104 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_118 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opOn
d_opOn_132 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_opOn_132 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v7
                      -> coe d_addR_40 v0 v2 v3 (d_nth_90 (coe v0) (coe v1) (coe v7))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v7
                      -> coe d_addN_44 v0 v2 v3 v7
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v7
                      -> coe d_subR_42 v0 v2 v3 (d_nth_90 (coe v0) (coe v1) (coe v7))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v7
                      -> coe d_subN_46 v0 v2 v3 v7
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opsOn
d_opsOn_166 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsOn_166 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_opOn_132 (coe v0) (coe v1) (coe v2) (coe v2) (coe v4))
             (coe d_opsOn_166 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.mvIn
d_mvIn_180 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_mvIn_180 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_eqR_38 v0 v2 v1)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe d_mvR_50 v0 v1 v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.firstC
d_firstC_186 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_firstC_186 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v5
        -> case coe v4 of
             []
               -> coe
                    d_mvIn_180 (coe v0) (coe v2)
                    (coe d_nth_90 (coe v0) (coe v1) (coe v5))
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       d_opOn_132 (coe v0) (coe v1) (coe v2)
                       (coe d_nth_90 (coe v0) (coe v1) (coe v5)) (coe v6))
                    (coe d_opsOn_166 (coe v0) (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_liN_48 v0 v2 v5)
             (coe d_opsOn_166 (coe v0) (coe v1) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.laterR
d_laterR_212 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_laterR_212 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v5
        -> case coe v4 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v6 v7 -> coe d_readsR_118 (coe v0) (coe v1) (coe v2) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v5
        -> coe d_readsR_118 (coe v0) (coe v1) (coe v2) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainInto
d_chainInto_238 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_chainInto_238 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_firstC_186 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6))
             (coe d_mvIn_180 (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainCode
d_chainCode_250 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_chainCode_250 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v4 v5
        -> coe
             d_chainInto_238 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_laterR_212 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5))
                (coe d_spare_54 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.isChain
d_isChain_260 ::
  T_ThreeAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> Bool
d_isChain_260 ~v0 v1 = du_isChain_260 v1
du_isChain_260 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> Bool
du_isChain_260 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.inline?
d_inline'63'_266 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_266 v0 ~v1 ~v2 v3 = du_inline'63'_266 v0 v3
du_inline'63'_266 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_266 v0 v1
  = coe
      du_isChain_260
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm'45'bound_56 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.codeOr
d_codeOr_270 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_codeOr_270 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_250 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_52 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.rsigop
d_rsigop_286 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_286 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_286 v0 v3 v4 v5
du_rsigop_286 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_286 v0 v1 v2 v3
  = coe
      d_codeOr_270 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm'45'bound_56 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.mvIn-all
d_mvIn'45'all_348 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mvIn'45'all_348 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10
  = du_mvIn'45'all_348 v0 v7 v9 v10
du_mvIn'45'all_348 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_mvIn'45'all_348 v0 v1 v2 v3
  = coe
      du_ifAll_360 (coe v1) (coe v2) (coe v3) (coe d_eqR_38 v0 v3 v2)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.ifAll
d_ifAll_360 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny ->
  Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ifAll_360 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10 v11
  = du_ifAll_360 v7 v9 v10 v11
du_ifAll_360 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ifAll_360 v0 v1 v2 v3
  = if coe v3
      then coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      else coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v0 v1 v2)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opOn-all
d_opOn'45'all_370 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
d_opOn'45'all_370 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7 ~v8 v9 v10 v11 v12
  = du_opOn'45'all_370 v0 v2 v3 v4 v5 v9 v10 v11 v12
du_opOn'45'all_370 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> AgdaAny
du_opOn'45'all_370 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v8 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
        -> case coe v9 of
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
               -> case coe v10 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v11
                      -> coe v1 v6 v7 (d_nth_90 (coe v0) (coe v5) (coe v11))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v11
                      -> coe v3 v6 v7 v11
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
               -> case coe v10 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v11
                      -> coe v2 v6 v7 (d_nth_90 (coe v0) (coe v5) (coe v11))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v11
                      -> coe v4 v6 v7 v11
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opsOn-all
d_opsOn'45'all_410 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsOn'45'all_410 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7 ~v8 v9 v10 v11
  = du_opsOn'45'all_410 v0 v2 v3 v4 v5 v9 v10 v11
du_opsOn'45'all_410 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsOn'45'all_410 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v8 v9
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe
                du_opOn'45'all_370 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v6) (coe v8))
             (coe
                du_opsOn'45'all_410 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.firstC-all
d_firstC'45'all_432 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_firstC'45'all_432 v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11 v12
  = du_firstC'45'all_432 v0 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12
du_firstC'45'all_432 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_firstC'45'all_432 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v9 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v11
        -> case coe v10 of
             []
               -> coe
                    du_mvIn'45'all_348 (coe v0) (coe v6) (coe v8)
                    (coe d_nth_90 (coe v0) (coe v7) (coe v11))
             (:) v12 v13
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                    (coe
                       du_opOn'45'all_370 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v7) (coe v8) (coe d_nth_90 (coe v0) (coe v7) (coe v11))
                       (coe v12))
                    (coe
                       du_opsOn'45'all_410 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v7) (coe v8) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v11
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v5 v8 v11)
             (coe
                du_opsOn'45'all_410 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7) (coe v8) (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.chainCode-all
d_chainCode'45'all_464 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainCode'45'all_464 v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 v11
  = du_chainCode'45'all_464 v0 v2 v3 v4 v5 v6 v7 v9 v10 v11
du_chainCode'45'all_464 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainCode'45'all_464 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v10 v11
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_firstC_186 (coe v0) (coe v7)
                (coe du_t_478 (coe v0) (coe v7) (coe v8) (coe v10) (coe v11))
                (coe v10) (coe v11))
             (coe
                du_firstC'45'all_432 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7)
                (coe du_t_478 (coe v0) (coe v7) (coe v8) (coe v10) (coe v11))
                (coe v10) (coe v11))
             (coe
                du_mvIn'45'all_348 (coe v0) (coe v6) (coe v8)
                (coe du_t_478 (coe v0) (coe v7) (coe v8) (coe v10) (coe v11)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.t
d_t_478 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_478 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 v11 v12
  = du_t_478 v0 v9 v10 v11 v12
du_t_478 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_478 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_laterR_212 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe d_spare_54 (coe v0)) (coe v2)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.codeOr-all
d_codeOr'45'all_486 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_486 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = du_codeOr'45'all_486 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
du_codeOr'45'all_486 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_486 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
        -> coe
             du_chainCode'45'all_464 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v8) (coe v9) (coe v11)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.rsigop-all
d_rsigop'45'all_508 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_508 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 v11 v12
                    v13
  = du_rsigop'45'all_508 v0 v2 v3 v4 v5 v6 v7 v8 v11 v12 v13
du_rsigop'45'all_508 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_508 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_codeOr'45'all_486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v9) (coe v10)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm'45'bound_56 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v8)))
