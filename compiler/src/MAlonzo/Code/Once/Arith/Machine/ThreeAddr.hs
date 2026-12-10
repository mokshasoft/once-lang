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
  = C_constructor_66 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> Integer -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     AgdaAny AgdaAny AgdaAny Integer
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Reg
d_Reg_38 :: T_ThreeAddrArch_8 -> ()
d_Reg_38 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.Ins
d_Ins_40 :: T_ThreeAddrArch_8 -> ()
d_Ins_40 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.eqR
d_eqR_42 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_42 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addR
d_addR_44 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_44 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subR
d_subR_46 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_46 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.addN
d_addN_48 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_48 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.subN
d_subN_50 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_50 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.mulR
d_mulR_52 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_mulR_52 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.liN
d_liN_54 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_54 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.mvR
d_mvR_56 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_56 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.trapI
d_trapI_58 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_58 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.spare
d_spare_60 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_60 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.spareL
d_spareL_62 :: T_ThreeAddrArch_8 -> AgdaAny
d_spareL_62 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddrArch.imm-bound
d_imm'45'bound_64 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_64 v0
  = case coe v0 of
      C_constructor_66 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Ins
d_Ins_74 :: T_ThreeAddrArch_8 -> ()
d_Ins_74 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.Reg
d_Reg_76 :: T_ThreeAddrArch_8 -> ()
d_Reg_76 = erased
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addN
d_addN_78 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_addN_78 v0 = coe d_addN_48 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.addR
d_addR_80 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_addR_80 v0 = coe d_addR_44 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.eqR
d_eqR_82 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_82 v0 = coe d_eqR_42 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.imm-bound
d_imm'45'bound_84 :: T_ThreeAddrArch_8 -> Integer
d_imm'45'bound_84 v0 = coe d_imm'45'bound_64 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.liN
d_liN_86 :: T_ThreeAddrArch_8 -> AgdaAny -> Integer -> AgdaAny
d_liN_86 v0 = coe d_liN_54 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.mulR
d_mulR_88 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_mulR_88 v0 = coe d_mulR_52 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.mvR
d_mvR_90 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mvR_90 v0 = coe d_mvR_56 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.spare
d_spare_92 :: T_ThreeAddrArch_8 -> AgdaAny
d_spare_92 v0 = coe d_spare_60 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.spareL
d_spareL_94 :: T_ThreeAddrArch_8 -> AgdaAny
d_spareL_94 v0 = coe d_spareL_62 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subN
d_subN_96 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> Integer -> AgdaAny
d_subN_96 v0 = coe d_subN_50 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.subR
d_subR_98 ::
  T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_subR_98 v0 = coe d_subR_46 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr._.trapI
d_trapI_100 :: T_ThreeAddrArch_8 -> AgdaAny
d_trapI_100 v0 = coe d_trapI_58 (coe v0)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.nth
d_nth_102 :: T_ThreeAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_102 v0 v1 v2
  = case coe v1 of
      [] -> coe d_spare_60 (coe v0)
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_102 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsL
d_readsL_116 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 -> Bool
d_readsL_116 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v4
        -> coe d_eqR_42 v0 (d_nth_102 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.readsR
d_readsR_130 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_130 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_116 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_130 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opOn
d_opOn_144 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [AgdaAny]
d_opOn_144 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v5 of
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_addR_44 v0 v2 v3 (d_nth_102 (coe v0) (coe v1) (coe v7)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_addN_48 v0 v2 v3 v7)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_subR_46 v0 v2 v3 (d_nth_102 (coe v0) (coe v1) (coe v7)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_subN_50 v0 v2 v3 v7)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_mulR_52 v0 v2 v3 (d_nth_102 (coe v0) (coe v1) (coe v7)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_liN_54 v0 (d_spareL_62 (coe v0)) v7)
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe d_mulR_52 v0 v2 v3 (d_spareL_62 (coe v0)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.opsOn
d_opsOn_194 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsOn_194 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_opOn_144 (coe v0) (coe v1) (coe v2) (coe v2) (coe v4))
             (coe d_opsOn_194 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.mvIn
d_mvIn_208 :: T_ThreeAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_mvIn_208 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_eqR_42 v0 v2 v1)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe d_mvR_56 v0 v1 v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.firstC
d_firstC_214 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_firstC_214 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v5
        -> case coe v4 of
             []
               -> coe
                    d_mvIn_208 (coe v0) (coe v2)
                    (coe d_nth_102 (coe v0) (coe v1) (coe v5))
             (:) v6 v7
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_opOn_144 (coe v0) (coe v1) (coe v2)
                       (coe d_nth_102 (coe v0) (coe v1) (coe v5)) (coe v6))
                    (coe d_opsOn_194 (coe v0) (coe v1) (coe v2) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_liN_54 v0 v2 v5)
             (coe d_opsOn_194 (coe v0) (coe v1) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.laterR
d_laterR_240 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_laterR_240 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v5
        -> case coe v4 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v6 v7 -> coe d_readsR_130 (coe v0) (coe v1) (coe v2) (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v5
        -> coe d_readsR_130 (coe v0) (coe v1) (coe v2) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainInto
d_chainInto_266 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_chainInto_266 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_firstC_214 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6))
             (coe d_mvIn_208 (coe v0) (coe v2) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.chainCode
d_chainCode_278 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_chainCode_278 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v4 v5
        -> coe
             d_chainInto_266 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_laterR_240 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5))
                (coe d_spare_60 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.isChain
d_isChain_288 ::
  T_ThreeAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> Bool
d_isChain_288 ~v0 v1 = du_isChain_288 v1
du_isChain_288 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> Bool
du_isChain_288 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.inline?
d_inline'63'_294 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_294 v0 ~v1 ~v2 v3 = du_inline'63'_294 v0 v3
du_inline'63'_294 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_294 v0 v1
  = coe
      du_isChain_288
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_64 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.codeOr
d_codeOr_298 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 -> [AgdaAny]
d_codeOr_298 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_278 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_58 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.rsigop
d_rsigop_314 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_314 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_314 v0 v3 v4 v5
du_rsigop_314 ::
  T_ThreeAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_314 v0 v1 v2 v3
  = coe
      d_codeOr_298 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_64 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.mvIn-all
d_mvIn'45'all_384 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_mvIn'45'all_384 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11
  = du_mvIn'45'all_384 v0 v8 v10 v11
du_mvIn'45'all_384 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_mvIn'45'all_384 v0 v1 v2 v3
  = coe
      du_ifAll_396 (coe v1) (coe v2) (coe v3) (coe d_eqR_42 v0 v3 v2)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.ifAll
d_ifAll_396 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny ->
  Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ifAll_396 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
  = du_ifAll_396 v8 v10 v11 v12
du_ifAll_396 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  AgdaAny ->
  Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ifAll_396 v0 v1 v2 v3
  = if coe v3
      then coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      else coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v0 v1 v2)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opOn-all
d_opOn'45'all_406 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opOn'45'all_406 v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12 v13
  = du_opOn'45'all_406 v0 v2 v3 v4 v5 v6 v7 v10 v11 v12 v13
du_opOn'45'all_406 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opOn'45'all_406 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
        -> case coe v11 of
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
               -> case coe v12 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v1 v8 v9 (d_nth_102 (coe v0) (coe v7) (coe v13)))
                           (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v3 v8 v9 v13)
                           (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
               -> case coe v12 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v2 v8 v9 (d_nth_102 (coe v0) (coe v7) (coe v13)))
                           (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v4 v8 v9 v13)
                           (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
               -> case coe v12 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v5 v8 v9 (d_nth_102 (coe v0) (coe v7) (coe v13)))
                           (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v13
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe v6 (d_spareL_62 (coe v0)) v13)
                           (coe
                              MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                              (coe v5 v8 v9 (d_spareL_62 (coe v0)))
                              (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.opsOn-all
d_opsOn'45'all_462 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsOn'45'all_462 v0 ~v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 v10 v11 v12
  = du_opsOn'45'all_462 v0 v2 v3 v4 v5 v6 v7 v10 v11 v12
du_opsOn'45'all_462 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsOn'45'all_462 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v9 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v10 v11
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe d_opOn_144 (coe v0) (coe v7) (coe v8) (coe v8) (coe v10))
             (coe
                du_opOn'45'all_406 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v8) (coe v10))
             (coe
                du_opsOn'45'all_462 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8) (coe v11))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.firstC-all
d_firstC'45'all_484 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_firstC'45'all_484 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12 v13
  = du_firstC'45'all_484 v0 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13
du_firstC'45'all_484 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_firstC'45'all_484 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v10 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_18 v12
        -> case coe v11 of
             []
               -> coe
                    du_mvIn'45'all_384 (coe v0) (coe v7) (coe v9)
                    (coe d_nth_102 (coe v0) (coe v8) (coe v12))
             (:) v13 v14
               -> coe
                    MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                    (coe
                       d_opOn_144 (coe v0) (coe v8) (coe v9)
                       (coe d_nth_102 (coe v0) (coe v8) (coe v12)) (coe v13))
                    (coe
                       du_opOn'45'all_406 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v6) (coe v8) (coe v9)
                       (coe d_nth_102 (coe v0) (coe v8) (coe v12)) (coe v13))
                    (coe
                       du_opsOn'45'all_462 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v6) (coe v8) (coe v9) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_20 v12
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v6 v9 v12)
             (coe
                du_opsOn'45'all_462 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v8) (coe v9) (coe v11))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.chainCode-all
d_chainCode'45'all_516 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainCode'45'all_516 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 v12
  = du_chainCode'45'all_516 v0 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12
du_chainCode'45'all_516 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainCode'45'all_516 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_32 v11 v12
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_firstC_214 (coe v0) (coe v8)
                (coe du_t_530 (coe v0) (coe v8) (coe v9) (coe v11) (coe v12))
                (coe v11) (coe v12))
             (coe
                du_firstC'45'all_484 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v6) (coe v7) (coe v8)
                (coe du_t_530 (coe v0) (coe v8) (coe v9) (coe v11) (coe v12))
                (coe v11) (coe v12))
             (coe
                du_mvIn'45'all_384 (coe v0) (coe v7) (coe v9)
                (coe du_t_530 (coe v0) (coe v8) (coe v9) (coe v11) (coe v12)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only._.t
d_t_530 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_530 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11 v12 v13
  = du_t_530 v0 v10 v11 v12 v13
du_t_530 ::
  T_ThreeAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_16 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_530 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_laterR_240 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe d_spare_60 (coe v0)) (coe v2)
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.codeOr-all
d_codeOr'45'all_538 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_538 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = du_codeOr'45'all_538 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_codeOr'45'all_538 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_22 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_538 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v12
        -> coe
             du_chainCode'45'all_516 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v7) (coe v9) (coe v10) (coe v12)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v8
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.ThreeAddr.ThreeAddr.Only.rsigop-all
d_rsigop'45'all_560 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_560 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 ~v11 v12
                    v13 v14
  = du_rsigop'45'all_560 v0 v2 v3 v4 v5 v6 v7 v8 v9 v12 v13 v14
du_rsigop'45'all_560 ::
  T_ThreeAddrArch_8 ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_560 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      du_codeOr'45'all_538 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_94
         (coe d_imm'45'bound_64 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v9)))
