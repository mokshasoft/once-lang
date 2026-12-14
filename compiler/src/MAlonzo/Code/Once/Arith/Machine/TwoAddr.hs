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

module MAlonzo.Code.Once.Arith.Machine.TwoAddr where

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

-- Once.Arith.Machine.TwoAddr.TwoAddrArch
d_TwoAddrArch_8 = ()
data T_TwoAddrArch_8
  = C_constructor_78 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny) (Integer -> AgdaAny)
                     (AgdaAny -> Maybe AgdaAny) (AgdaAny -> Maybe Integer)
                     (AgdaAny -> AgdaAny -> Bool) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> Integer -> Bool -> [AgdaAny]) AgdaAny AgdaAny Integer
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Reg
d_Reg_44 :: T_TwoAddrArch_8 -> ()
d_Reg_44 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Opnd
d_Opnd_46 :: T_TwoAddrArch_8 -> ()
d_Opnd_46 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Ins
d_Ins_48 :: T_TwoAddrArch_8 -> ()
d_Ins_48 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.eqR
d_eqR_50 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_50 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regO
d_regO_52 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_52 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immO
d_immO_54 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_54 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regOf
d_regOf_56 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_56 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immOf
d_immOf_58 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe Integer
d_immOf_58 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.readsO
d_readsO_60 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_60 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.movI
d_movI_62 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_62 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.addI
d_addI_64 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_64 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.subI
d_subI_66 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_66 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.mulI
d_mulI_68 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_68 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.divI
d_divI_70 ::
  T_TwoAddrArch_8 -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_divI_70 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.trapI
d_trapI_72 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_72 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v15
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.spare
d_spare_74 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_74 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.imm-bound
d_imm'45'bound_76 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_76 v0
  = case coe v0 of
      C_constructor_78 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
        -> coe v17
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Ins
d_Ins_86 :: T_TwoAddrArch_8 -> ()
d_Ins_86 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Opnd
d_Opnd_88 :: T_TwoAddrArch_8 -> ()
d_Opnd_88 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Reg
d_Reg_90 :: T_TwoAddrArch_8 -> ()
d_Reg_90 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.addI
d_addI_92 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_92 v0 = coe d_addI_64 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.divI
d_divI_94 ::
  T_TwoAddrArch_8 -> AgdaAny -> Integer -> Bool -> [AgdaAny]
d_divI_94 v0 = coe d_divI_70 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.eqR
d_eqR_96 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_96 v0 = coe d_eqR_50 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.imm-bound
d_imm'45'bound_98 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_98 v0 = coe d_imm'45'bound_76 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immO
d_immO_100 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_100 v0 = coe d_immO_54 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immOf
d_immOf_102 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe Integer
d_immOf_102 v0 = coe d_immOf_58 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.movI
d_movI_104 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_104 v0 = coe d_movI_62 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.mulI
d_mulI_106 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_mulI_106 v0 = coe d_mulI_68 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.readsO
d_readsO_108 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_108 v0 = coe d_readsO_60 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regO
d_regO_110 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_110 v0 = coe d_regO_52 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regOf
d_regOf_112 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_112 v0 = coe d_regOf_56 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.spare
d_spare_114 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_114 v0 = coe d_spare_74 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.subI
d_subI_116 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_116 v0 = coe d_subI_66 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.trapI
d_trapI_118 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_118 v0 = coe d_trapI_72 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr.nth
d_nth_120 :: T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_120 v0 v1 v2
  = case coe v1 of
      [] -> coe d_regO_52 v0 (d_spare_74 (coe v0))
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_120 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.opnd
d_opnd_134 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 -> AgdaAny
d_opnd_134 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v3
        -> coe d_nth_120 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v3
        -> coe d_immO_54 v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsL
d_readsL_144 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 -> Bool
d_readsL_144 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v4
        -> coe d_readsO_60 v0 (d_nth_120 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsR
d_readsR_158 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_158 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_144 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_158 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap1
d_swap1_172 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_COp_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26
d_swap1_172 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe d_readsL_144 (coe v0) (coe v1) (coe v2) (coe v5))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_readsL_144 (coe v0) (coe v1) (coe v2) (coe v4))))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 (coe v5)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 (coe v4)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v5))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap
d_swap_184 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26
d_swap_184 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 v4 v5
        -> case coe v5 of
             (:) v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v8 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_172 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                             -> case coe v7 of
                                  []
                                    -> coe
                                         d_swap1_172 (coe v0) (coe v1) (coe v2) (coe v8) (coe v4)
                                         (coe v9)
                                  _ -> coe v3
                           _ -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movReg
d_movReg_208 ::
  T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny -> AgdaAny -> [AgdaAny]
d_movReg_208 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_eqR_50 v0 v4 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_movI_62 v0 (coe d_regO_52 v0 v1) v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_movI_62 v0 (coe d_regO_52 v0 v1) v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movIn
d_movIn_220 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_movIn_220 v0 v1 v2
  = coe
      d_movReg_208 (coe v0) (coe v1) (coe d_regOf_56 v0 v2) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.opsCode
d_opsCode_226 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsCode_226 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_addI_64 v0 (coe d_regO_52 v0 v2)
                              (d_opnd_134 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_subI_66 v0 (coe d_regO_52 v0 v2)
                              (d_opnd_134 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe d_mulI_68 v0 v2 (d_opnd_134 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
                      -> case coe v7 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v8
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe d_trapI_72 (coe v0))
                                  (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v8
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     d_divI_70 v0 v2 v8
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
                      -> case coe v7 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v8
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe d_trapI_72 (coe v0))
                                  (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v8
                             -> coe
                                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                  (coe
                                     d_divI_70 v0 v2 v8
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe d_opsCode_226 (coe v0) (coe v1) (coe v2) (coe v5))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainInto
d_chainInto_288 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> [AgdaAny]
d_chainInto_288 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_movIn_220 (coe v0) (coe v3)
                (coe d_opnd_134 (coe v0) (coe v1) (coe v5)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_226 (coe v0) (coe v1) (coe v3) (coe v6))
                (coe d_movIn_220 (coe v0) (coe v2) (coe d_regO_52 v0 v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainSwapped
d_chainSwapped_300 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> [AgdaAny]
d_chainSwapped_300 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 v4 v5
        -> coe
             d_chainInto_288 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readsR_158 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe d_spare_74 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainCode
d_chainCode_310 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> [AgdaAny]
d_chainCode_310 v0 v1 v2 v3
  = coe
      d_chainSwapped_300 (coe v0) (coe v1) (coe v2)
      (coe d_swap_184 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.Arith.Machine.TwoAddr.TwoAddr.isChain
d_isChain_318 ::
  T_TwoAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> Bool
d_isChain_318 ~v0 v1 = du_isChain_318 v1
du_isChain_318 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> Bool
du_isChain_318 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.inline?
d_inline'63'_324 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_324 v0 ~v1 ~v2 v3 = du_inline'63'_324 v0 v3
du_inline'63'_324 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_324 v0 v1
  = coe
      MAlonzo.Code.Once.Arith.Machine.Chain.d_safeDiv_100
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_180
         (d_imm'45'bound_76 (coe v0))
         (MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.inlineL
d_inlineL_332 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_inlineL_332 v0 ~v1 ~v2 v3 v4 = du_inlineL_332 v0 v3 v4
du_inlineL_332 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
du_inlineL_332 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.Chain.d_safeDiv_100
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_164
         (coe d_imm'45'bound_76 (coe v0)) (coe v2)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.litsOf
d_litsOf_338 ::
  T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> Maybe Integer
d_litsOf_338 v0 v1 v2
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v2 of
             0 -> coe d_immOf_58 v0 v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_litsOf_338 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.codeOr
d_codeOr_352 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 -> [AgdaAny]
d_codeOr_352 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_310 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_72 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.rsigop
d_rsigop_368 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_368 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_368 v0 v3 v4 v5
du_rsigop_368 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_368 v0 v1 v2 v3
  = coe
      d_codeOr_352 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_164
         (coe d_imm'45'bound_76 (coe v0))
         (coe d_litsOf_338 (coe v0) (coe v2))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.nthQ
d_nthQ_428 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
d_nthQ_428 v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13
  = du_nthQ_428 v0 v2 v11 v12 v13
du_nthQ_428 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> AgdaAny
du_nthQ_428 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe v1 (d_spare_74 (coe v0))
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7 v8
        -> case coe v2 of
             (:) v9 v10
               -> case coe v4 of
                    0 -> coe v7
                    _ -> let v11 = subInt (coe v4) (coe (1 :: Integer)) in
                         coe
                           (coe du_nthQ_428 (coe v0) (coe v1) (coe v10) (coe v8) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opndQ
d_opndQ_446 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 -> AgdaAny
d_opndQ_446 v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13
  = du_opndQ_446 v0 v2 v3 v11 v12 v13
du_opndQ_446 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 -> AgdaAny
du_opndQ_446 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v6
        -> coe du_nthQ_428 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v6 -> coe v2 v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.ifAll
d_ifAll_460 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  Bool ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ifAll_460 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
            v13
  = du_ifAll_460 v11 v13
du_ifAll_460 ::
  Bool ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ifAll_460 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      else coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v1
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.movReg-all
d_movReg'45'all_476 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_movReg'45'all_476 v0 ~v1 v2 ~v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                    v12 v13 v14
  = du_movReg'45'all_476 v0 v2 v5 v11 v12 v13 v14
du_movReg'45'all_476 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  Maybe AgdaAny ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_movReg'45'all_476 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             du_ifAll_460 (coe d_eqR_50 v0 v7 v3)
             (coe v2 (coe d_regO_52 v0 v3) v5 (coe v1 v3) v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe v2 (coe d_regO_52 v0 v3) v5 (coe v1 v3) v6)
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.opsCode-all
d_opsCode'45'all_498 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_opsCode'45'all_498 v0 ~v1 v2 v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11 v12
                     v13 v14
  = du_opsCode'45'all_498 v0 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13 v14
du_opsCode'45'all_498 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_opsCode'45'all_498 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v12 v13
        -> case coe v12 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v3 (coe d_regO_52 v0 v10) (d_opnd_134 (coe v0) (coe v8) (coe v15))
                              (coe v1 v10)
                              (coe
                                 du_opndQ_446 (coe v0) (coe v1) (coe v2) (coe v8) (coe v9)
                                 (coe v15)))
                           (coe
                              du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v13))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v4 (coe d_regO_52 v0 v10) (d_opnd_134 (coe v0) (coe v8) (coe v15))
                              (coe v1 v10)
                              (coe
                                 du_opndQ_446 (coe v0) (coe v1) (coe v2) (coe v8) (coe v9)
                                 (coe v15)))
                           (coe
                              du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v13))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cmul_14
                      -> coe
                           MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                           (coe
                              v5 v10 (d_opnd_134 (coe v0) (coe v8) (coe v15))
                              (coe
                                 du_opndQ_446 (coe v0) (coe v1) (coe v2) (coe v8) (coe v9)
                                 (coe v15)))
                           (coe
                              du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                              (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v13))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cdiv_16
                      -> case coe v15 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v16
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6
                                  (coe
                                     du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v13))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v16
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                                  (coe
                                     d_divI_70 v0 v10 v16
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe v7 v10 v16 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                  (coe
                                     du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_crem_18
                      -> case coe v15 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_22 v16
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6
                                  (coe
                                     du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v13))
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_24 v16
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                                  (coe
                                     d_divI_70 v0 v10 v16
                                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe v7 v10 v16 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                                  (coe
                                     du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                                     (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.chainSwapped-all
d_chainSwapped'45'all_566 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_chainSwapped'45'all_566 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11
                          v12 v13 v14
  = du_chainSwapped'45'all_566
      v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
du_chainSwapped'45'all_566 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_chainSwapped'45'all_566 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
                           v12
  = case coe v12 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_36 v13 v14
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe
                d_movReg_208 (coe v0)
                (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14))
                (coe d_regOf_56 v0 (d_opnd_134 (coe v0) (coe v9) (coe v13)))
                (coe d_opnd_134 (coe v0) (coe v9) (coe v13)))
             (coe
                du_movReg'45'all_476 (coe v0) (coe v1) (coe v3)
                (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14))
                (coe d_regOf_56 v0 (d_opnd_134 (coe v0) (coe v9) (coe v13)))
                (coe d_opnd_134 (coe v0) (coe v9) (coe v13))
                (coe
                   du_opndQ_446 (coe v0) (coe v1) (coe v2) (coe v9) (coe v10)
                   (coe v13)))
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
                (coe
                   d_opsCode_226 (coe v0) (coe v9)
                   (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14)) (coe v14))
                (coe
                   du_opsCode'45'all_498 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
                   (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14)) (coe v14))
                (coe
                   du_movReg'45'all_476 (coe v0) (coe v1) (coe v3) (coe v11)
                   (coe
                      d_regOf_56 v0
                      (coe
                         d_regO_52 v0 (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14))))
                   (coe
                      d_regO_52 v0 (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14)))
                   (coe v1 (coe du_t_582 (coe v0) (coe v9) (coe v11) (coe v14)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only._.t
d_t_582 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_20 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
d_t_582 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12 v13
        ~v14 v15
  = du_t_582 v0 v11 v13 v15
du_t_582 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> AgdaAny
du_t_582 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_readsR_158 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_spare_74 (coe v0)) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.codeOr-all
d_codeOr'45'all_590 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_codeOr'45'all_590 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14
  = du_codeOr'45'all_590 v0 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
du_codeOr'45'all_590 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_26 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_codeOr'45'all_590 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = case coe v12 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
        -> coe
             du_chainSwapped'45'all_566 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10)
             (coe v11) (coe d_swap_184 (coe v0) (coe v9) (coe v11) (coe v13))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v7
             (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.Only.rsigop-all
d_rsigop'45'all_614 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_rsigop'45'all_614 v0 ~v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12
                    v13 v14 v15 v16
  = du_rsigop'45'all_614 v0 v2 v3 v5 v6 v7 v8 v9 v10 v13 v14 v15 v16
du_rsigop'45'all_614 ::
  T_TwoAddrArch_8 ->
  (AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  AgdaAny ->
  (AgdaAny ->
   Integer ->
   Bool -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_rsigop'45'all_614 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      du_codeOr'45'all_590 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v10) (coe v12) (coe v11)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSemL_164
         (coe d_imm'45'bound_76 (coe v0))
         (coe d_litsOf_338 (coe v0) (coe v10))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v9)))
