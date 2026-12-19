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

module MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Reads where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.Recognise.Reads._.Fuelled
d_Fuelled_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> () -> ()
d_Fuelled_28 = erased
-- Once.LinCore.CoreOpt.Recognise.Reads._.SV
d_SV_30 a0 = ()
-- Once.LinCore.CoreOpt.Recognise.Reads.Reads
d_Reads_102 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Reads_102 = erased
-- Once.LinCore.CoreOpt.Recognise.Reads.component
d_component_108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_Path_68 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_component_108 ~v0 v1 ~v2 v3 v4 = du_component_108 v1 v3 v4
du_component_108 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_Path_68 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_component_108 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v9 v10
                      -> coe du_component_108 (coe v7) (coe v6) (coe v9)
                    _ -> coe v2
             _ -> coe v2
      MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v6
        -> case coe v0 of
             MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v7 v8
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v9 v10
                      -> coe du_component_108 (coe v8) (coe v6) (coe v10)
                    _ -> coe v2
             _ -> coe v2
      _ -> coe v2
-- Once.LinCore.CoreOpt.Recognise.Reads.both
d_both_120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_both_120 ~v0 v1 v2 = du_both_120 v1 v2
du_both_120 ::
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  (Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_both_120 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_bindF_964 (coe v0)
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_bindF_964 (coe v1)
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                         (coe
                            addInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3)))
                         (coe
                            addInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))))
-- Once.LinCore.CoreOpt.Recognise.Reads.reads
d_reads_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_reads_138 v0 v1 v2
  = case coe v1 of
      0 -> coe
             (\ v3 ->
                coe MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_unread_950)
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_tick_982
                (coe d_readsOf_140 (coe v0) (coe v3) (coe v2)))
-- Once.LinCore.CoreOpt.Recognise.Reads.readsOf
d_readsOf_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_readsOf_140 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                (coe (0 :: Integer)))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v3 v4
        -> coe
             du_both_120 (coe d_reads_138 (coe v0) (coe v1) (coe v3))
             (coe d_reads_138 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v3
        -> coe d_reads_138 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v3
        -> coe d_reads_138 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v3
        -> case coe v3 of
             0 -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (1 :: Integer))
                       (coe (0 :: Integer)))
             1 -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                       (coe (1 :: Integer)))
             _ -> coe
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                       (coe (0 :: Integer)))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'hidden_786
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                (coe (0 :: Integer)))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                (coe (0 :: Integer)))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v3 v4
        -> coe
             du_opReads_146 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_sem_118
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3)))
             (coe v4)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lam1_802 v3 v4 v5 v6 v7 v8 v9
        -> coe d_reads_138 (coe v0) (coe v1) (coe v9)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω_812 v3 v4 v5 v6 v7 v8 v9
        -> coe d_reads_138 (coe v0) (coe v1) (coe v9)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω'7580'_822 v3 v4 v5 v6 v7 v8 v9
        -> coe d_reads_138 (coe v0) (coe v1) (coe v9)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'ct_824 v3
        -> coe d_reads_138 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v3
        -> coe d_reads_138 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v3 v4 v5
        -> coe
             du_both_120 (coe d_reads_138 (coe v0) (coe v1) (coe v3))
             (coe
                du_both_120 (coe d_reads_138 (coe v0) (coe v1) (coe v4))
                (coe d_reads_138 (coe v0) (coe v1) (coe v5)))
      MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v3 v4
        -> coe
             du_both_120
             (coe
                d_reads_138 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784
                   (coe v3)))
             (coe d_reads_138 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.Recognise.Reads.opReads
d_opReads_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opReads_146 v0 ~v1 ~v2 v3 v4 v5 = du_opReads_146 v0 v3 v4 v5
du_opReads_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opReads_146 v0 v1 v2 v3
  = let v4 = d_reads_138 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v5 v6 v7
           -> coe
                du_blockReads_152 (coe v0) (coe v5) (coe v1) (coe v7) (coe v3)
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Recognise.Reads.blockReads
d_blockReads_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Type.T_NumType_6 ->
  Integer ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blockReads_152 v0 v1 ~v2 v3 v4 v5
  = du_blockReads_152 v0 v1 v3 v4 v5
du_blockReads_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  Integer ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blockReads_152 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.IR.C_alit_14 v5
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                (coe (0 :: Integer)))
      MAlonzo.Code.Once.Arith.Machine.IR.C_aflit_16 v5
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.du_give_954
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
                (coe (0 :: Integer)))
      MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v6
        -> coe
             d_reads_138 (coe v0) (coe v2)
             (coe du_component_108 (coe v1) (coe v6) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_amul_32 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_adiv_36 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_amod_38 v5 v6
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_aneg_42 v6
        -> coe
             du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4)
      MAlonzo.Code.Once.Arith.Machine.IR.C_ai2f_44 v5
        -> coe
             du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v5) (coe v4)
      MAlonzo.Code.Once.Arith.Machine.IR.C_acmp_46 v5 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      MAlonzo.Code.Once.Arith.Machine.IR.C_afcmp_48 v5 v6 v7
        -> coe
             du_both_120
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v6) (coe v4))
             (coe
                du_blockReads_152 (coe v0) (coe v1) (coe v2) (coe v7) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
