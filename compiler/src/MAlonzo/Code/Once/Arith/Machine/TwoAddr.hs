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
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.Arith.Machine.TwoAddr.TwoAddrArch
d_TwoAddrArch_8 = ()
data T_TwoAddrArch_8
  = C_constructor_66 (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny) (Integer -> AgdaAny)
                     (AgdaAny -> Maybe AgdaAny) (AgdaAny -> AgdaAny -> Bool)
                     (AgdaAny -> AgdaAny -> AgdaAny) (AgdaAny -> AgdaAny -> AgdaAny)
                     (AgdaAny -> AgdaAny -> AgdaAny) AgdaAny AgdaAny Integer
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Reg
d_Reg_38 :: T_TwoAddrArch_8 -> ()
d_Reg_38 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Opnd
d_Opnd_40 :: T_TwoAddrArch_8 -> ()
d_Opnd_40 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.Ins
d_Ins_42 :: T_TwoAddrArch_8 -> ()
d_Ins_42 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.eqR
d_eqR_44 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_44 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regO
d_regO_46 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_46 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.immO
d_immO_48 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_48 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.regOf
d_regOf_50 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_50 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.readsO
d_readsO_52 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_52 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.movI
d_movI_54 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_54 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.addI
d_addI_56 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_56 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.subI
d_subI_58 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_58 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v11
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.trapI
d_trapI_60 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_60 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.spare
d_spare_62 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_62 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddrArch.imm-bound
d_imm'45'bound_64 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_64 v0
  = case coe v0 of
      C_constructor_66 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 -> coe v14
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Ins
d_Ins_74 :: T_TwoAddrArch_8 -> ()
d_Ins_74 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Opnd
d_Opnd_76 :: T_TwoAddrArch_8 -> ()
d_Opnd_76 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.Reg
d_Reg_78 :: T_TwoAddrArch_8 -> ()
d_Reg_78 = erased
-- Once.Arith.Machine.TwoAddr.TwoAddr._.addI
d_addI_80 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_addI_80 v0 = coe d_addI_56 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.eqR
d_eqR_82 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_eqR_82 v0 = coe d_eqR_44 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.imm-bound
d_imm'45'bound_84 :: T_TwoAddrArch_8 -> Integer
d_imm'45'bound_84 v0 = coe d_imm'45'bound_64 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.immO
d_immO_86 :: T_TwoAddrArch_8 -> Integer -> AgdaAny
d_immO_86 v0 = coe d_immO_48 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.movI
d_movI_88 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_movI_88 v0 = coe d_movI_54 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.readsO
d_readsO_90 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> Bool
d_readsO_90 v0 = coe d_readsO_52 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regO
d_regO_92 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny
d_regO_92 v0 = coe d_regO_46 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.regOf
d_regOf_94 :: T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny
d_regOf_94 v0 = coe d_regOf_50 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.spare
d_spare_96 :: T_TwoAddrArch_8 -> AgdaAny
d_spare_96 v0 = coe d_spare_62 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.subI
d_subI_98 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> AgdaAny
d_subI_98 v0 = coe d_subI_58 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr._.trapI
d_trapI_100 :: T_TwoAddrArch_8 -> AgdaAny
d_trapI_100 v0 = coe d_trapI_60 (coe v0)
-- Once.Arith.Machine.TwoAddr.TwoAddr.nth
d_nth_102 :: T_TwoAddrArch_8 -> [AgdaAny] -> Integer -> AgdaAny
d_nth_102 v0 v1 v2
  = case coe v1 of
      [] -> coe d_regO_46 v0 (d_spare_62 (coe v0))
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe d_nth_102 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.opnd
d_opnd_116 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 -> AgdaAny
d_opnd_116 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v3
        -> coe d_nth_102 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v3
        -> coe d_immO_48 v0 v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsL
d_readsL_126 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 -> Bool
d_readsL_126 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v4
        -> coe d_readsO_52 v0 (d_nth_102 (coe v0) (coe v1) (coe v4)) v2
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.readsR
d_readsR_140 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_140 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_126 (coe v0) (coe v1) (coe v2) (coe v7))
                    (coe d_readsR_140 (coe v0) (coe v1) (coe v2) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.swap
d_swap_154 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20
d_swap_154 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v4 v5
        -> case coe v5 of
             (:) v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v8 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                             -> case coe v7 of
                                  []
                                    -> coe
                                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                         (coe
                                            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                            (coe d_readsL_126 (coe v0) (coe v1) (coe v2) (coe v9))
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.d_not_22
                                               (coe
                                                  d_readsL_126 (coe v0) (coe v1) (coe v2)
                                                  (coe v4))))
                                         (coe
                                            MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30
                                            (coe v9)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v8) (coe v4))
                                               (coe v7)))
                                         (coe v3)
                                  _ -> coe v3
                           _ -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movReg
d_movReg_170 ::
  T_TwoAddrArch_8 -> AgdaAny -> Maybe AgdaAny -> AgdaAny -> [AgdaAny]
d_movReg_170 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_eqR_44 v0 v4 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe d_movI_54 v0 (coe d_regO_46 v0 v1) v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_movI_54 v0 (coe d_regO_46 v0 v1) v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.movIn
d_movIn_182 :: T_TwoAddrArch_8 -> AgdaAny -> AgdaAny -> [AgdaAny]
d_movIn_182 v0 v1 v2
  = coe
      d_movReg_170 (coe v0) (coe v1) (coe d_regOf_50 v0 v2) (coe v2)
-- Once.Arith.Machine.TwoAddr.TwoAddr.opsCode
d_opsCode_188 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [AgdaAny]
d_opsCode_188 v0 v1 v2 v3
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
                              d_addI_56 v0 (coe d_regO_46 v0 v2)
                              (d_opnd_116 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_188 (coe v0) (coe v1) (coe v2) (coe v5))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              d_subI_58 v0 (coe d_regO_46 v0 v2)
                              (d_opnd_116 (coe v0) (coe v1) (coe v7)))
                           (coe d_opsCode_188 (coe v0) (coe v1) (coe v2) (coe v5))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainInto
d_chainInto_210 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_chainInto_210 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                d_movIn_182 (coe v0) (coe v3)
                (coe d_opnd_116 (coe v0) (coe v1) (coe v5)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_188 (coe v0) (coe v1) (coe v3) (coe v6))
                (coe d_movIn_182 (coe v0) (coe v2) (coe d_regO_46 v0 v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainSwapped
d_chainSwapped_222 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_chainSwapped_222 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v4 v5
        -> coe
             d_chainInto_210 (coe v0) (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readsR_140 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe d_spare_62 (coe v0)) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.chainCode
d_chainCode_232 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_chainCode_232 v0 v1 v2 v3
  = coe
      d_chainSwapped_222 (coe v0) (coe v1) (coe v2)
      (coe d_swap_154 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.Arith.Machine.TwoAddr.TwoAddr.isChain
d_isChain_240 ::
  T_TwoAddrArch_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> Bool
d_isChain_240 ~v0 v1 = du_isChain_240 v1
du_isChain_240 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> Bool
du_isChain_240 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.inline?
d_inline'63'_246 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline'63'_246 v0 ~v1 ~v2 v3 = du_inline'63'_246 v0 v3
du_inline'63'_246 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_inline'63'_246 v0 v1
  = coe
      du_isChain_240
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm'45'bound_64 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
-- Once.Arith.Machine.TwoAddr.TwoAddr.codeOr
d_codeOr_250 ::
  T_TwoAddrArch_8 ->
  [AgdaAny] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> [AgdaAny]
d_codeOr_250 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe d_chainCode_232 (coe v0) (coe v1) (coe v2) (coe v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_trapI_60 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Arith.Machine.TwoAddr.TwoAddr.rsigop
d_rsigop_266 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
d_rsigop_266 v0 ~v1 ~v2 v3 v4 v5 = du_rsigop_266 v0 v3 v4 v5
du_rsigop_266 ::
  T_TwoAddrArch_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [AgdaAny] -> AgdaAny -> [AgdaAny]
du_rsigop_266 v0 v1 v2 v3
  = coe
      d_codeOr_250 (coe v0) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm'45'bound_64 (coe v0))
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v1)))
