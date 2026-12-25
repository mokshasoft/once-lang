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

module MAlonzo.Code.Once.LinCore.VCode.Compile.LitFuse where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.Arith.Type
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Compile.LitFuse.Info
d_Info_12 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_Info_12 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 (coe v1)
      (coe
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v0
         (coe MAlonzo.Code.Once.Arith.Type.C_NInt_8) v2)
      (coe v3) (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98)
-- Once.LinCore.VCode.Compile.LitFuse.Blk
d_Blk_22 ::
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_Blk_22 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910
         (coe
            MAlonzo.Code.Once.Arith.Machine.IR.d_shape'45'as'45'type_50
            (coe v0))
         (coe
            MAlonzo.Code.Once.Arith.Machine.IR.d_numtype'45'as'45'type_56
            (coe MAlonzo.Code.Once.Arith.Type.C_NInt_8))
         (coe d_Info_12 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v5)))
-- Once.LinCore.VCode.Compile.LitFuse.PlusV
d_PlusV_34 a0 = ()
data T_PlusV_34 = C_pv_48
-- Once.LinCore.VCode.Compile.LitFuse.plusV
d_plusV_52 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_PlusV_34
d_plusV_52 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v3 v4 v5 v6 v7
                  -> case coe v5 of
                       MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v8 v9 v10 v11
                         -> case coe v9 of
                              MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v12 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.Arith.Type.C_NInt_8
                                       -> case coe v11 of
                                            MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                                              -> case coe v7 of
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v17
                                                     -> coe
                                                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                          (coe C_pv_48)
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.LitFuse.AddE
d_AddE_64 :: MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10
d_AddE_64
  = coe
      MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24
      (coe
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20
         (coe
            MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80
            (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70)))
      (coe
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20
         (coe
            MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88
            (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70)))
-- Once.LinCore.VCode.Compile.LitFuse.AddOp
d_AddOp_66 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_AddOp_66 v0 v1 v2
  = coe
      d_Blk_22
      (coe
         MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12))
      (coe v0) (coe d_AddE_64)
      (coe
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106
         (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98)
         (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 (coe v2))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe v1)
-- Once.LinCore.VCode.Compile.LitFuse.AddV
d_AddV_74 a0 = ()
data T_AddV_74 = C_av_82
-- Once.LinCore.VCode.Compile.LitFuse.avAt
d_avAt_92 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer -> Integer -> Integer -> Maybe T_AddV_74
d_avAt_92 ~v0 v1 v2 ~v3 = du_avAt_92 v1 v2
du_avAt_92 :: Integer -> Integer -> Maybe T_AddV_74
du_avAt_92 v0 v1
  = coe
      du_at_106
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.LitFuse._.at
d_at_106 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_AddV_74
d_at_106 ~v0 ~v1 ~v2 ~v3 v4 = du_at_106 v4
du_at_106 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_AddV_74
du_at_106 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_av_82))
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LitFuse.addV
d_addV_110 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_AddV_74
d_addV_110 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v3 v4 v5 v6 v7
                  -> case coe v5 of
                       MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v8 v9 v10 v11
                         -> case coe v9 of
                              MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v12 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.Arith.Type.C_NInt_8
                                       -> case coe v14 of
                                            MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v18 v19
                                              -> case coe v18 of
                                                   MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v21
                                                     -> case coe v21 of
                                                          MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v25
                                                            -> case coe v12 of
                                                                 MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16 v26 v27
                                                                   -> case coe v25 of
                                                                        MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                          -> case coe v19 of
                                                                               MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v29
                                                                                 -> case coe v29 of
                                                                                      MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v33
                                                                                        -> case coe
                                                                                                  v33 of
                                                                                             MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70
                                                                                               -> case coe
                                                                                                         v10 of
                                                                                                    MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v36 v37
                                                                                                      -> case coe
                                                                                                                v36 of
                                                                                                           MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                                                                                                             -> case coe
                                                                                                                       v37 of
                                                                                                                  MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                                                                                                                    -> case coe
                                                                                                                              v11 of
                                                                                                                         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
                                                                                                                           -> case coe
                                                                                                                                     v6 of
                                                                                                                                (:) v38 v39
                                                                                                                                  -> case coe
                                                                                                                                            v38 of
                                                                                                                                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v40
                                                                                                                                         -> case coe
                                                                                                                                                   v40 of
                                                                                                                                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v41
                                                                                                                                                -> case coe
                                                                                                                                                          v39 of
                                                                                                                                                     (:) v42 v43
                                                                                                                                                       -> case coe
                                                                                                                                                                 v42 of
                                                                                                                                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v44
                                                                                                                                                              -> case coe
                                                                                                                                                                        v43 of
                                                                                                                                                                   []
                                                                                                                                                                     -> case coe
                                                                                                                                                                               v7 of
                                                                                                                                                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v45
                                                                                                                                                                            -> coe
                                                                                                                                                                                 du_avAt_92
                                                                                                                                                                                 (coe
                                                                                                                                                                                    v41)
                                                                                                                                                                                 (coe
                                                                                                                                                                                    v45)
                                                                                                                                                                          _ -> coe
                                                                                                                                                                                 v1
                                                                                                                                                                   _ -> coe
                                                                                                                                                                          v1
                                                                                                                                                            _ -> coe
                                                                                                                                                                   v1
                                                                                                                                                     _ -> coe
                                                                                                                                                            v1
                                                                                                                                              _ -> coe
                                                                                                                                                     v1
                                                                                                                                       _ -> coe
                                                                                                                                              v1
                                                                                                                                _ -> coe
                                                                                                                                       v1
                                                                                                                         _ -> coe
                                                                                                                                v1
                                                                                                                  _ -> coe
                                                                                                                         v1
                                                                                                           _ -> coe
                                                                                                                  v1
                                                                                                    _ -> coe
                                                                                                           v1
                                                                                             _ -> coe
                                                                                                    v1
                                                                                      _ -> coe v1
                                                                               _ -> coe v1
                                                                        _ -> coe v1
                                                                 _ -> coe v1
                                                          _ -> coe v1
                                                   _ -> coe v1
                                            _ -> coe v1
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.LitFuse.plusI
d_plusI_122 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_PlusV_34 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_plusI_122 v0 v1 v2
  = coe
      seq (coe v1)
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v4 v5 v6 v7 v8
                  -> case coe v6 of
                       MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v9 v10 v11 v12
                         -> case coe v10 of
                              MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v13 v14 v15
                                -> case coe v8 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v18
                                       -> coe
                                            d_Blk_22 (coe v13) (coe v9)
                                            (coe
                                               MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v15
                                               (coe
                                                  MAlonzo.Code.Once.Arith.Machine.IR.C_alit_14
                                                  (coe v2)))
                                            (coe v11) (coe v7) (coe v18)
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LitFuse.IdOp
d_IdOp_136 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_IdOp_136 v0 v1
  = coe
      d_Blk_22
      (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
      (coe v0)
      (coe
         MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_here'45'int_70))
      (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 (coe v1)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe v1)
-- Once.LinCore.VCode.Compile.LitFuse.dstP
d_dstP_144 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_PlusV_34 -> Integer
d_dstP_144 v0 v1
  = coe
      seq (coe v1)
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v3 v4 v5 v6 v7
                  -> case coe v7 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v8 -> coe v8
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LitFuse.Pass.good
d_good_164 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> Bool
d_good_164 v0 v1 ~v2 v3 = du_good_164 v0 v1 v3
du_good_164 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> Bool
du_good_164 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v5 v6 v7 v8 v9
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_964 v1 v5 v6 v7)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_inlineL_970 v1 v5 v6 v7
                             (MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLits_802 (coe v8))))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_988 v1 v5 v6 v7
                                (MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropndLits_802 (coe v8))))
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.d_ropnds'45'fit_816 (coe v0)
                             (coe v0) (coe v8)))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.LitFuse.Pass.fires
d_fires_180 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 -> Bool
d_fires_180 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe du_good_164 (coe v0) (coe v1) (coe v3))
         (coe du_good_164 (coe v0) (coe v1) (coe v4)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_good_164 (coe v0) (coe v1) (coe v5))
            (coe du_good_164 (coe v0) (coe v1) (coe v6)))
         (coe
            ltInt (coe addInt (coe v2 v5) (coe v2 v6))
            (coe addInt (coe v2 v3) (coe v2 v4))))
-- Once.LinCore.VCode.Compile.LitFuse.Pass.pairOf
d_pairOf_194 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_PlusV_34 ->
  T_AddV_74 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_pairOf_194 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      seq (coe v6)
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776 v9
           -> case coe v9 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v10 v11 v12 v13 v14
                  -> case coe v12 of
                       MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v15 v16 v17 v18
                         -> case coe v13 of
                              (:) v19 v20
                                -> case coe v19 of
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v21
                                       -> case coe v21 of
                                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v22
                                              -> case coe v20 of
                                                   (:) v23 v24
                                                     -> case coe v23 of
                                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v25
                                                            -> coe
                                                                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                 (coe
                                                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                                                    (coe
                                                                       eqInt
                                                                       (coe
                                                                          d_dstP_144 (coe v3)
                                                                          (coe v5))
                                                                       (coe v22))
                                                                    (coe
                                                                       d_fires_180 (coe v0) (coe v1)
                                                                       (coe v2) (coe v3)
                                                                       (coe
                                                                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
                                                                          (coe
                                                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910
                                                                             (coe
                                                                                MAlonzo.Code.Once.Arith.Machine.IR.d_shape'45'as'45'type_50
                                                                                (coe
                                                                                   MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)))
                                                                             (coe
                                                                                MAlonzo.Code.Once.Arith.Machine.IR.d_numtype'45'as'45'type_56
                                                                                (coe
                                                                                   MAlonzo.Code.Once.Arith.Type.C_NInt_8))
                                                                             (coe
                                                                                MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124
                                                                                (coe v15)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.SigOp.Info.C_blockV_86
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
                                                                                      (coe
                                                                                         MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12))
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Arith.Type.C_NInt_8)
                                                                                   d_AddE_64)
                                                                                (coe
                                                                                   MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98)
                                                                                   (coe
                                                                                      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98))
                                                                                (coe
                                                                                   MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98))
                                                                             (coe
                                                                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                (coe v19)
                                                                                (coe
                                                                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                                   (coe v23)
                                                                                   (coe
                                                                                      MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                                                                             (coe v21)))
                                                                       (coe
                                                                          d_plusI_122 (coe v3)
                                                                          (coe v5) (coe v25))
                                                                       (coe
                                                                          d_IdOp_136 (coe v15)
                                                                          (coe v22))))
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                    (coe
                                                                       d_plusI_122 (coe v3) (coe v5)
                                                                       (coe v25))
                                                                    (coe
                                                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                       (coe
                                                                          d_IdOp_136 (coe v15)
                                                                          (coe v22))
                                                                       (coe v7)))
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                                                    (coe v3) (coe v8))
                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                            _ -> MAlonzo.RTE.mazUnreachableError
                                     _ -> MAlonzo.RTE.mazUnreachableError
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LitFuse.Pass.pairAt
d_pairAt_216 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  Maybe T_PlusV_34 ->
  Maybe T_AddV_74 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_pairAt_216 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
               -> coe
                    d_pairOf_194 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                    (coe v10) (coe v7) (coe v8)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LitFuse.Pass.fuse
d_fuse_248 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_fuse_248 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe d_fuseAt_250 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LitFuse.Pass.fuseAt
d_fuseAt_250 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_fuseAt_250 v0 v1 v2 v3 v4
  = case coe v4 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v4)
      (:) v5 v6
        -> coe
             d_pairAt_216 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe d_plusV_52 (coe v3)) (coe d_addV_110 (coe v5))
             (coe d_fuse_248 (coe v0) (coe v1) (coe v2) (coe v6))
             (coe d_fuseAt_250 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
