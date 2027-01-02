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

module MAlonzo.Code.Once.LinCore.VCode.Passes.Decided where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Codegen.PushCheck
import qualified MAlonzo.Code.Once.CCC.Codegen.RoomChecks
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.ClosureMoves
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CanonicalName
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.LinCore.Bridge.Program.Build
import qualified MAlonzo.Code.Once.LinCore.Compile.ImageAndFile
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverDec
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Program
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Segmented
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Soundness
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FramedForms
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.High
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.Vop
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.WalkDecided
import qualified MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Backend
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Passes.Decided.yn
d_yn_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_yn_14 ~v0 ~v1 v2 = du_yn_14 v2
du_yn_14 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_yn_14 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe seq (coe v2) (coe ("yes" :: Data.Text.Text))
             else coe seq (coe v2) (coe ("no" :: Data.Text.Text))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided.pushWhyB
d_pushWhyB_24 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhyB_24 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_pushWhyB_24 v0 v2 v3 v4 v5 v6 v7
du_pushWhyB_24 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_pushWhyB_24 v0 v1 v2 v3 v4 v5 v6
  = case coe v1 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then coe seq (coe v8) (coe ("" :: Data.Text.Text))
             else coe
                    seq (coe v8)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (" (" :: Data.Text.Text)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          (d_pushWhyText_370
                             (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
                          (")" :: Data.Text.Text)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided.refused
d_refused_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_refused_32 v0 v1 v2 v3
  = coe
      d_go_62 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3420
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
-- Once.LinCore.VCode.Passes.Decided._.on
d_on_42 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_on_42 ~v0 ~v1 ~v2 ~v3 v4 = du_on_42 v4
du_on_42 :: Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_on_42 v0
  = if coe v0
      then coe (" walk" :: Data.Text.Text)
      else coe ("" :: Data.Text.Text)
-- Once.LinCore.VCode.Passes.Decided._.kind
d_kind_46 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_kind_46 v0 ~v1 ~v2 ~v3 v4 v5 = du_kind_46 v0 v4 v5
du_kind_46 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_kind_46 v0 v1 v2
  = let v3 = "other" :: Data.Text.Text in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v4 v5 v6 v10
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v11 v12 v13
                  -> case coe v11 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v15
                                -> coe
                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                     ("fold" :: Data.Text.Text)
                                     (coe
                                        du_on_42
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2774
                                           (coe
                                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                              (coe v0))
                                           (coe v1)
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092
                                              v4 v5 v6 v10)))
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v4 v5 v6 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v12 v13 v14
                  -> case coe v12 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                                -> case coe v16 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                       -> coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            ("lent fold" :: Data.Text.Text)
                                            (coe
                                               du_on_42
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_walkOn_2774
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                     (coe v0))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                                     (coe v12)
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                     (coe v14))
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                                     v4 v5 v6 v11)))
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kcopy_1116
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v5 v6 v7
                  -> case coe v5 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                         -> coe ("copy" :: Data.Text.Text)
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfree_1120
           -> coe ("free" :: Data.Text.Text)
         _ -> coe v3)
-- Once.LinCore.VCode.Passes.Decided._.one
d_one_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_one_56 v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_one_56 v0 v4 v5 v6
du_one_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_one_56 v0 v1 v2 v3
  = if coe v3
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe du_kind_46 (coe v0) (coe v1) (coe v2)) (";" :: Data.Text.Text)
-- Once.LinCore.VCode.Passes.Decided._.go
d_go_62 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_62 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe ("" :: Data.Text.Text)
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (coe
                du_one_56 (coe v0)
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5))
                (coe
                   MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept.d_mapArm'63'_978
                      (coe v0) (coe v1) (coe v2) (coe v3)
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v5))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v5)))))
             (d_go_62 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided.opNames
d_opNames_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 -> Bool
d_opNames_74 v0 v1 v2 v3 v4 v5
  = coe
      du_at_124
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v6 v7 ->
               coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe du_nm_108 (coe v6))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       du_nm_108
                       (coe
                          MAlonzo.Code.Once.LinCore.Lower.du_opSig_782 (coe v6)
                          (coe
                             MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'of_18
                             (coe
                                MAlonzo.Code.Once.SigOp.Info.d_sem_118
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v6))))))
                    (coe v7))))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3130
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
               (coe
                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
               (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
               (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
-- Once.LinCore.VCode.Passes.Decided._._.Compiled
d_Compiled_90 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.H
d_H_96 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_H_96 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v0)
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.N
d_N_98 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  Integer
d_N_98 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_N_66 (coe v0)
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.VP
d_VP_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_VP_100 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v0)
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.free
d_free_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_free_102 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64 (coe v0)
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.imageR
d_imageR_104 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imageR_104 = erased
-- Once.LinCore.VCode.Passes.Decided._._.Compiled.mainF
d_mainF_106 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainF_106 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60 (coe v0)
-- Once.LinCore.VCode.Passes.Decided._.nm
d_nm_108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nm_108 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_nm_108 v6
du_nm_108 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nm_108 v0
  = coe
      MAlonzo.Code.Once.SigOp.Info.d_name_116
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))
-- Once.LinCore.VCode.Passes.Decided._.known
d_known_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_known_112 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_known_112 v6 v7
du_known_112 ::
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_known_112 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v3 v4 v5
           -> coe
                MAlonzo.Code.Data.Bool.ListAction.du_any_14
                (coe
                   (\ v6 ->
                      MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                        (coe
                           MAlonzo.Code.Once.CanonicalName.d__'8799''7580'__4
                           (coe du_nm_108 (coe v3)) (coe v6))))
                (coe v0)
         _ -> coe v2)
-- Once.LinCore.VCode.Passes.Decided._.at
d_at_124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  Bool
d_at_124 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 = du_at_124 v6 v8
du_at_124 ::
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  Bool
du_at_124 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
         (coe du_known_112 (coe v0)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v1)))
-- Once.LinCore.VCode.Passes.Decided.decisions
d_decisions_144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_decisions_144 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("noPass " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_yn_14
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_noPass'63'_264
               (coe v0) (coe v1) (coe v2) (coe v3)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" noArm " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_yn_14
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_noArm'63'_156
                     (coe
                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                     (coe
                        MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                        (coe
                           MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                        (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                        (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                        (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (" recArms " :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        du_yn_14
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_recArms'63'_234
                           (coe
                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                           (coe
                              MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                              (coe
                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                              (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (" listArms " :: Data.Text.Text)
                        (coe
                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                           (coe
                              du_yn_14
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_listArms'63'_278
                                 (coe
                                    MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                    (coe v0))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                                    (coe
                                       MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                       (coe v0))
                                    (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                                    (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                    (coe v3))))
                           (coe
                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                              (" walkArms " :: Data.Text.Text)
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 (coe
                                    du_yn_14
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_walkArms'63'_346
                                       (coe
                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                          (coe v0))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                                          (coe
                                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                             (coe v0))
                                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                          (coe v1) (coe v2)
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                          (coe v3))))
                                 (coe
                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                    (" mapArms " :: Data.Text.Text)
                                    (coe
                                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                       (coe
                                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                          (coe
                                             MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept.d_mapArms'63'_1038
                                                (coe v0) (coe v1) (coe v2) (coe v3)))
                                          (coe ("yes" :: Data.Text.Text))
                                          (coe
                                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                             ("no (" :: Data.Text.Text)
                                             (coe
                                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                (d_refused_32 (coe v0) (coe v1) (coe v2) (coe v3))
                                                (")" :: Data.Text.Text))))
                                       (coe
                                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                          (" listCov " :: Data.Text.Text)
                                          (coe
                                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                             (coe
                                                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverDec.du_allCov_502
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                      (coe v0))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                                                      (coe
                                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                         (coe v0))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                      (coe v1) (coe v2)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                      (coe v3))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6944
                                                      (coe
                                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                         (coe v0))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                      (coe v1) (coe v2) (coe v3)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                                                         (coe
                                                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                            (coe v0))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                         (coe v1) (coe v2)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe v3)))
                                                   (coe
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3420
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3432
                                                         (coe
                                                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                            (coe v0))
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                         (coe v1) (coe v2)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                         (coe v3))))
                                                (coe ("yes" :: Data.Text.Text))
                                                (coe ("no" :: Data.Text.Text)))
                                             (coe
                                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                (" covered " :: Data.Text.Text)
                                                (coe
                                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                   (coe
                                                      du_yn_14
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_covered'63'_102
                                                         (coe v0) (coe v4) (coe v5)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
                                                            (coe v0) (coe v1) (coe v2) (coe v3)
                                                            (coe v4) (coe v5))))
                                                   (coe
                                                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                      (" nodes " :: Data.Text.Text)
                                                      (coe
                                                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                         (coe
                                                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided.d_nodesOK'63'_2242
                                                               (coe v0) (coe v1) (coe v2) (coe v3))
                                                            (coe ("yes" :: Data.Text.Text))
                                                            (coe ("no" :: Data.Text.Text)))
                                                         (coe
                                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                            (" lentRec " :: Data.Text.Text)
                                                            (coe
                                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                               (coe
                                                                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                  (coe
                                                                     MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided.d_lentRec'63'_2244
                                                                     (coe v0) (coe v1) (coe v2)
                                                                     (coe v3))
                                                                  (coe ("yes" :: Data.Text.Text))
                                                                  (coe ("no" :: Data.Text.Text)))
                                                               (coe
                                                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                  (" accCov " :: Data.Text.Text)
                                                                  (coe
                                                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                     (coe
                                                                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                        (coe
                                                                           MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept.d_accC'63'_1324
                                                                              (coe v0) (coe v1)
                                                                              (coe v2) (coe v3)))
                                                                        (coe
                                                                           ("yes"
                                                                            ::
                                                                            Data.Text.Text))
                                                                        (coe
                                                                           ("no"
                                                                            ::
                                                                            Data.Text.Text)))
                                                                     (coe
                                                                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                        (" walkCov "
                                                                         ::
                                                                         Data.Text.Text)
                                                                        (coe
                                                                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                           (coe
                                                                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.VCode.Passes.WalkDecided.d_walkCov'63'_3006
                                                                                 (coe v0) (coe v1)
                                                                                 (coe v2) (coe v3))
                                                                              (coe
                                                                                 ("yes"
                                                                                  ::
                                                                                  Data.Text.Text))
                                                                              (coe
                                                                                 ("no"
                                                                                  ::
                                                                                  Data.Text.Text)))
                                                                           (coe
                                                                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                              (" segmented "
                                                                               ::
                                                                               Data.Text.Text)
                                                                              (coe
                                                                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                 (coe
                                                                                    du_yn_14
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.VCode.Check.Segmented.du_segmented'63'_170
                                                                                       (coe v0)
                                                                                       (coe v4)
                                                                                       (coe v5)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
                                                                                          (coe v0)
                                                                                          (coe v1)
                                                                                          (coe v2)
                                                                                          (coe v3)
                                                                                          (coe v4)
                                                                                          (coe
                                                                                             v5))))
                                                                                 (coe
                                                                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                    (" opNames "
                                                                                     ::
                                                                                     Data.Text.Text)
                                                                                    (coe
                                                                                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                       (coe
                                                                                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                                                                          (coe
                                                                                             d_opNames_74
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v3)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                v5))
                                                                                          (coe
                                                                                             ("yes"
                                                                                              ::
                                                                                              Data.Text.Text))
                                                                                          (coe
                                                                                             ("no"
                                                                                              ::
                                                                                              Data.Text.Text)))
                                                                                       (coe
                                                                                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                          (" pushCovered "
                                                                                           ::
                                                                                           Data.Text.Text)
                                                                                          (coe
                                                                                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                             (coe
                                                                                                du_yn_14
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_pushCovered'63'_106
                                                                                                   (coe
                                                                                                      v0)
                                                                                                   (coe
                                                                                                      v4)
                                                                                                   (coe
                                                                                                      v5)
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
                                                                                                      (coe
                                                                                                         v0)
                                                                                                      (coe
                                                                                                         v1)
                                                                                                      (coe
                                                                                                         v2)
                                                                                                      (coe
                                                                                                         v3)
                                                                                                      (coe
                                                                                                         v4)
                                                                                                      (coe
                                                                                                         v5))))
                                                                                             (coe
                                                                                                du_pushWhyB_24
                                                                                                (coe
                                                                                                   v0)
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_pushCovered'63'_106
                                                                                                   (coe
                                                                                                      v0)
                                                                                                   (coe
                                                                                                      v4)
                                                                                                   (coe
                                                                                                      v5)
                                                                                                   (coe
                                                                                                      MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
                                                                                                      (coe
                                                                                                         v0)
                                                                                                      (coe
                                                                                                         v1)
                                                                                                      (coe
                                                                                                         v2)
                                                                                                      (coe
                                                                                                         v3)
                                                                                                      (coe
                                                                                                         v4)
                                                                                                      (coe
                                                                                                         v5)))
                                                                                                (coe
                                                                                                   v1)
                                                                                                (coe
                                                                                                   v2)
                                                                                                (coe
                                                                                                   v3)
                                                                                                (coe
                                                                                                   v4)
                                                                                                (coe
                                                                                                   v5)))))))))))))))))))))))))))))))
-- Once.LinCore.VCode.Passes.Decided.atET
d_atET_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1336 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_atET_156 v0 v1 v2 v3 v4 v5
  = coe
      d_decisions_144 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1344 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1346
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1714
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1348 (coe v1))
            (coe v2) (coe v3)))
      (coe v4) (coe v5)
-- Once.LinCore.VCode.Passes.Decided.line
d_line_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1336 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_line_168 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("decided " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20 v8
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (": " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (d_atET_156
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe
                     MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt.d_opsAt_10 (coe v6)
                     (coe v7) (coe v5)))
               ("\n" :: Data.Text.Text))))
-- Once.LinCore.VCode.Passes.Decided.linesET
d_linesET_186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1336 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_linesET_186 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_line_168
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_96)
         (coe ("slab" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (d_line_168
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_98)
            (coe ("pool" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (d_line_168
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_96)
               (coe ("slab.ia" :: Data.Text.Text)))
            (d_line_168
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_98)
               (coe ("pool.ia" :: Data.Text.Text)))))
-- Once.LinCore.VCode.Passes.Decided.decidedText
d_decidedText_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_decidedText_198 v0 v1 v2 v3 v4 v5
  = coe
      d_linesET_186 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1352
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe v1))
      (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Passes.Decided.pushIm
d_pushIm_210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_pushIm_210 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_232
      (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_expandV_210
         (coe v8) (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_joinV_220
            (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_194
               (coe
                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
               (coe
                  MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt.d_opsAt_10 (coe v8)
                  (coe v7)
                  (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_40 (coe v1)))
               (coe v3) (coe v4) (coe v5) (coe v6))))
-- Once.LinCore.VCode.Passes.Decided.pushYN
d_pushYN_226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushYN_226 ~v0 v1 v2 = du_pushYN_226 v1 v2
du_pushYN_226 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_pushYN_226 v0 v1
  = if coe v0
      then coe ("yes" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("no (" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
                (")" :: Data.Text.Text))
-- Once.LinCore.VCode.Passes.Decided.pushLn
d_pushLn_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushLn_232 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("decided push " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20 v9
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (": " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_pushYN_226
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.PushCheck.d_pushOK'63'_1622 (coe v0)
                     (coe
                        d_pushIm_210 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                        (coe v6) (coe v7) (coe v8)))
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.PushCheck.d_pushWhy_2036 (coe v0)
                     (coe
                        d_pushIm_210 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                        (coe v6) (coe v7) (coe v8))))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (" clos " :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        du_pushYN_226
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.ClosureMoves.d_closOK'63'_112
                           (d_pushIm_210
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8)))
                        (coe ("a call past the save's moves" :: Data.Text.Text)))
                     ("\n" :: Data.Text.Text))))))
-- Once.LinCore.VCode.Passes.Decided.pushText
d_pushText_252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushText_252 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_pushLn_232
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_96)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe ("slab" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (d_pushLn_232
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_98)
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe ("pool" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (d_pushLn_232
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_96)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe ("slab.ia" :: Data.Text.Text)))
            (d_pushLn_232
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_98)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe ("pool.ia" :: Data.Text.Text)))))
-- Once.LinCore.VCode.Passes.Decided.flag
d_flag_264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_flag_264 ~v0 v1 v2 = du_flag_264 v1 v2
du_flag_264 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_flag_264 v0 v1
  = if coe v0
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" " :: Data.Text.Text) v1
-- Once.LinCore.VCode.Passes.Decided.whyOf
d_whyOf_274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_whyOf_274 v0 v1 v2 ~v3 v4 = du_whyOf_274 v0 v1 v2 v4
du_whyOf_274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_whyOf_274 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("main{" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_fw_344 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
               (coe v3)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_264
               (coe
                  eqInt
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                        (coe v3)))
                  (coe (0 :: Integer)))
               (coe ("retw" :: Data.Text.Text)))
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_flag_264
                  (coe
                     du_nil_300
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                           (coe v3))))
                  (coe ("params" :: Data.Text.Text)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (coe
                     du_flag_264
                     (coe
                        du_namedB_310 (coe v3)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                              (coe v3))))
                     (coe ("named" :: Data.Text.Text)))
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (" }" :: Data.Text.Text)
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (coe
                           du_funs_348 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe (0 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3)))
                        (coe du_prog_358 (coe v0) (coe v1) (coe v2) (coe v3))))))))
-- Once.LinCore.VCode.Passes.Decided._.nil
d_nil_300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  [Integer] -> Bool
d_nil_300 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_nil_300 v5
du_nil_300 :: [Integer] -> Bool
du_nil_300 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.anyN
d_anyN_302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  (Integer -> Bool) -> Integer -> Bool
d_anyN_302 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_anyN_302 v5 v6
du_anyN_302 :: (Integer -> Bool) -> Integer -> Bool
du_anyN_302 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v0 v2)
                (coe du_anyN_302 (coe v0) (coe v2)))
-- Once.LinCore.VCode.Passes.Decided._.namedB
d_namedB_310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_namedB_310 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_namedB_310 v4 v5
du_namedB_310 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_namedB_310 v0 v1
  = coe
      du_anyN_302
      (coe
         (\ v2 ->
            MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
              (coe
                 MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v1)
                 (coe
                    MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                    (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814 v2)))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_N_66 (coe v0))
-- Once.LinCore.VCode.Passes.Decided._.namedT
d_namedT_312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_namedT_312 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_namedT_312 v4 v5
du_namedT_312 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_namedT_312 v0 v1
  = coe
      du_anyN_302
      (coe
         (\ v2 ->
            MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
              (coe
                 MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v1)
                 (coe
                    MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24
                    (coe MAlonzo.Code.Once.LinCore.Lower.du_tl_826 (coe v2))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_N_66 (coe v0))
-- Once.LinCore.VCode.Passes.Decided._.allB
d_allB_322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_allB_322 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_allB_322 v5 v6
du_allB_322 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_allB_322 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allB_322 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.apartB
d_apartB_332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_apartB_332 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_apartB_332 v5
du_apartB_332 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_apartB_332 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_allB_322
                (coe
                   (\ v3 ->
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                        (coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                           (coe
                              MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v3))))))
                (coe v2))
             (coe du_apartB_332 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.vopP
d_vopP_340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_vopP_340 ~v0 ~v1 ~v2 ~v3 ~v4 = du_vopP_340
du_vopP_340 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_vopP_340
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopP_1828
-- Once.LinCore.VCode.Passes.Decided._.pOK
d_pOK_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pOK_342 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pOK_342
du_pOK_342 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pOK_342
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_pushOK_1832
-- Once.LinCore.VCode.Passes.Decided._.fw
d_fw_344 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_fw_344 v0 v1 v2 ~v3 v4 v5 = du_fw_344 v0 v1 v2 v4 v5
du_fw_344 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_fw_344 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (coe
         du_flag_264
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.d_validF_2080
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
            (coe v1) (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v3))
            (coe v4))
         (coe ("valid" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_flag_264
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsF_1658
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3))
               (coe v4))
            (coe ("calls" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_264
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_targetsF_1154
                  (coe v4))
               (coe ("targets" :: Data.Text.Text)))
            (coe
               du_flag_264
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cvP_710
                  (coe
                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                  (coe v0)
                  (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                  (coe v1) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v3))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64 (coe v3))
                  (coe v4))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  ("cover(cv0" :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        du_flag_264
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cv'8320'_706
                           (coe v4))
                        (coe ("no" :: Data.Text.Text)))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (" push:" :: Data.Text.Text)
                        (coe
                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                           (coe
                              du_flag_264
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64 v3
                                 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v4)))
                              (coe ("free" :: Data.Text.Text)))
                           (coe
                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                              (coe
                                 du_flag_264
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bareAt_3064
                                    (coe
                                       MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                       (coe v0))
                                    (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                    (coe v1) (coe v2)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68
                                       (coe v3))
                                    (coe v4))
                                 (coe ("bare" :: Data.Text.Text)))
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 (coe
                                    du_flag_264
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
                                       (coe
                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                          (coe v0))
                                       (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                       (coe v1) (coe v2)
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68
                                          (coe v3))
                                       (coe v4))
                                    (coe ("regFramed" :: Data.Text.Text)))
                                 (coe
                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                    (coe
                                       du_flag_264
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Compile.FramedForms.du_framedB_368
                                          (coe v4))
                                       (coe ("framedB" :: Data.Text.Text)))
                                    (coe
                                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                       (coe
                                          du_flag_264
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_framedOK_704
                                             (coe
                                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                (coe v0))
                                             (coe v0)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                             (coe v1) (coe v2)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68
                                                (coe v3))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64
                                                (coe v3))
                                             (coe v4))
                                          (coe ("framedOK" :: Data.Text.Text)))
                                       (coe
                                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                          (coe
                                             du_flag_264
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
                                                (coe du_vopP_340) (coe v4))
                                             (coe ("vopP" :: Data.Text.Text)))
                                          (coe
                                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                             (coe
                                                du_flag_264
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
                                                   (coe
                                                      du_pOK_342
                                                      (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246
                                                         (coe v4)))
                                                   (coe v4))
                                                (coe ("pushOK" :: Data.Text.Text)))
                                             (")" :: Data.Text.Text))))))))))))))
-- Once.LinCore.VCode.Passes.Decided._.funs
d_funs_348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_funs_348 v0 v1 v2 ~v3 v4 v5 v6 = du_funs_348 v0 v1 v2 v4 v5 v6
du_funs_348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_funs_348 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      [] -> coe ("" :: Data.Text.Text)
      (:) v6 v7
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" f" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v4)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   ("{" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_fw_344 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_flag_264
                            (coe
                               eqInt
                               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v6))
                               (coe (1 :: Integer)))
                            (coe ("retw" :: Data.Text.Text)))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               du_flag_264
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                  (coe
                                     du_namedB_310 (coe v3)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v6)))
                                  (coe
                                     du_namedT_312 (coe v3)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246
                                        (coe v6))))
                               (coe ("named" :: Data.Text.Text)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" }" :: Data.Text.Text)
                               (coe
                                  du_funs_348 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v7))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.prog
d_prog_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_prog_358 v0 v1 v2 ~v3 v4 = du_prog_358 v0 v1 v2 v4
du_prog_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_40 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_prog_358 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (" prog{" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_flag_264
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_retF_1350
               (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                  (coe v3)))
            (coe ("main-stays" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_264
               (coe
                  MAlonzo.Code.Data.Bool.Base.d_not_22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
                     (coe
                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                     (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                     (coe v1) (coe v2)
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v3))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                        (coe v3))))
               (coe ("main-plain" :: Data.Text.Text)))
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_flag_264
                  (coe
                     du_apartB_332
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                           (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3))))
                  (coe ("apart" :: Data.Text.Text)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (coe
                     du_flag_264
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_valid_210
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64 (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                           (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3)))
                     (coe ("free-ok" :: Data.Text.Text)))
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        du_flag_264
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_heldP_592 (coe v1)
                           (coe v2)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                              (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3186
                              (coe
                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                              (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                              (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_68 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_64 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_60
                                 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_62 (coe v3))))
                        (coe ("held" :: Data.Text.Text)))
                     (" }" :: Data.Text.Text))))))
-- Once.LinCore.VCode.Passes.Decided.pushWhyText
d_pushWhyText_370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhyText_370 v0 v1 v2 v3 v4 v5
  = coe
      du_whyOf_274 (coe v0) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_218
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
