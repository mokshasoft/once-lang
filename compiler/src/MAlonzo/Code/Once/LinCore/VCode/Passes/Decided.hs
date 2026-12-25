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
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Codegen.PushCheck
import qualified MAlonzo.Code.Once.CCC.Codegen.RoomChecks
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.LinCore.Bridge.Program.Build
import qualified MAlonzo.Code.Once.LinCore.Compile.ImageAndFile
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.ListMap.CoverDec
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Program
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Soundness
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.High
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.Vop
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.WalkDecided
import qualified MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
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
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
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
                          (d_pushWhyText_262
                             (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6))
                          (")" :: Data.Text.Text)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided.decisions
d_decisions_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_decisions_36 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("noPass " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_yn_14
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_noPass'63'_278
               (coe v0) (coe v1) (coe v2) (coe v3)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" noArm " :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_yn_14
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_noArm'63'_134
                     (coe
                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                     (coe
                        MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                           MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_recArms'63'_200
                           (coe
                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                           (coe
                              MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                 MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_listArms'63'_244
                                 (coe
                                    MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                    (coe v0))
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                       MAlonzo.Code.Once.LinCore.VCode.Shape.NoArm.du_walkArms'63'_288
                                       (coe
                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                          (coe v0))
                                       (coe
                                          MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                                MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept.d_mapArms'63'_1046
                                                (coe v0) (coe v1) (coe v2) (coe v3)))
                                          (coe ("yes" :: Data.Text.Text))
                                          (coe ("no" :: Data.Text.Text)))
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
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
                                                      (coe
                                                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                         (coe v0))
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                                                      (coe v1) (coe v2) (coe v3)
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                                      MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
                                                      (coe
                                                         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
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
                                                         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_covered'63'_100
                                                         (coe v0) (coe v4) (coe v5)
                                                         (coe
                                                            MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_232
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
                                                               MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided.d_nodesOK'63'_1792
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
                                                                     MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided.d_lentRec'63'_1794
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
                                                                              MAlonzo.Code.Once.LinCore.VCode.Passes.OpsKept.d_accC'63'_1248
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
                                                                                 MAlonzo.Code.Once.LinCore.VCode.Passes.WalkDecided.d_walkCov'63'_2330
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
                                                                              (" pushCovered "
                                                                               ::
                                                                               Data.Text.Text)
                                                                              (coe
                                                                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                                 (coe
                                                                                    du_yn_14
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_pushCovered'63'_104
                                                                                       (coe v0)
                                                                                       (coe v4)
                                                                                       (coe v5)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_232
                                                                                          (coe v0)
                                                                                          (coe v1)
                                                                                          (coe v2)
                                                                                          (coe v3)
                                                                                          (coe v4)
                                                                                          (coe
                                                                                             v5))))
                                                                                 (coe
                                                                                    du_pushWhyB_24
                                                                                    (coe v0)
                                                                                    (coe
                                                                                       MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.du_pushCovered'63'_104
                                                                                       (coe v0)
                                                                                       (coe v4)
                                                                                       (coe v5)
                                                                                       (coe
                                                                                          MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_232
                                                                                          (coe v0)
                                                                                          (coe v1)
                                                                                          (coe v2)
                                                                                          (coe v3)
                                                                                          (coe v4)
                                                                                          (coe v5)))
                                                                                    (coe v1)
                                                                                    (coe v2)
                                                                                    (coe v3)
                                                                                    (coe v4)
                                                                                    (coe
                                                                                       v5)))))))))))))))))))))))))))
-- Once.LinCore.VCode.Passes.Decided.atET
d_atET_48 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_atET_48 v0 v1 v2 v3 v4 v5
  = coe
      d_decisions_36 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreDefs_46
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline.d_coreTm_52
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
            (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_mainCore_1724
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe
               MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_rs_1358 (coe v1))
            (coe v2) (coe v3)))
      (coe v4) (coe v5)
-- Once.LinCore.VCode.Passes.Decided.line
d_line_60 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_428 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_line_60 v0 v1 v2 v3 v4 v5 v6 v7 v8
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
               (d_atET_48
                  (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe
                     MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_opsAt_52 (coe v6)
                     (coe v7) (coe v5)))
               ("\n" :: Data.Text.Text))))
-- Once.LinCore.VCode.Passes.Decided.linesET
d_linesET_78 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.Program.Build.T_ETProg_1346 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_linesET_78 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_line_60
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_430)
         (coe ("slab" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (d_line_60
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_432)
            (coe ("pool" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (d_line_60
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_430)
               (coe ("slab.ia" :: Data.Text.Text)))
            (d_line_60
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_432)
               (coe ("pool.ia" :: Data.Text.Text)))))
-- Once.LinCore.VCode.Passes.Decided.decidedText
d_decidedText_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_decidedText_90 v0 v1 v2 v3 v4 v5
  = coe
      d_linesET_78 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe v1))
      (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Passes.Decided.pushIm
d_pushIm_102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_428 ->
  Bool -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_pushIm_102 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_232
      (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_expandV_216
         (coe v8) (coe v7)
         (coe
            MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_joinV_226
            (coe v1)
            (coe
               MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_imageAtV_200
               (coe
                  MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
               (coe
                  MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_opsAt_52 (coe v8)
                  (coe v7)
                  (coe MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_40 (coe v1)))
               (coe v3) (coe v4) (coe v5) (coe v6))))
-- Once.LinCore.VCode.Passes.Decided.pushYN
d_pushYN_118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushYN_118 ~v0 v1 v2 = du_pushYN_118 v1 v2
du_pushYN_118 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_pushYN_118 v0 v1
  = if coe v0
      then coe ("yes" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("no (" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20 v1
                (")" :: Data.Text.Text))
-- Once.LinCore.VCode.Passes.Decided.pushLn
d_pushLn_124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_428 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushLn_124 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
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
                  du_pushYN_118
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.PushCheck.d_pushOK'63'_1338 (coe v0)
                     (coe
                        d_pushIm_102 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                        (coe v6) (coe v7) (coe v8)))
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.PushCheck.d_pushWhy_1712 (coe v0)
                     (coe
                        d_pushIm_102 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                        (coe v6) (coe v7) (coe v8))))
               ("\n" :: Data.Text.Text))))
-- Once.LinCore.VCode.Passes.Decided.pushText
d_pushText_144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Target.Backend.T_Backend_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushText_144 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (d_pushLn_124
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_430)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe ("slab" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (d_pushLn_124
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_432)
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
            (coe ("pool" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (d_pushLn_124
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_430)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe ("slab.ia" :: Data.Text.Text)))
            (d_pushLn_124
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_432)
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe ("pool.ia" :: Data.Text.Text)))))
-- Once.LinCore.VCode.Passes.Decided.flag
d_flag_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_flag_156 ~v0 v1 v2 = du_flag_156 v1 v2
du_flag_156 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_flag_156 v0 v1
  = if coe v0
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" " :: Data.Text.Text) v1
-- Once.LinCore.VCode.Passes.Decided.whyOf
d_whyOf_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_whyOf_166 v0 v1 v2 ~v3 v4 = du_whyOf_166 v0 v1 v2 v4
du_whyOf_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_whyOf_166 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("main{" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_fw_236 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
               (coe v3)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_156
               (coe
                  eqInt
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                        (coe v3)))
                  (coe (0 :: Integer)))
               (coe ("retw" :: Data.Text.Text)))
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_flag_156
                  (coe
                     du_nil_192
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                           (coe v3))))
                  (coe ("params" :: Data.Text.Text)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (coe
                     du_flag_156
                     (coe
                        du_namedB_202 (coe v3)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                              (coe v3))))
                     (coe ("named" :: Data.Text.Text)))
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (" }" :: Data.Text.Text)
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (coe
                           du_funs_240 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe (0 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3)))
                        (coe du_prog_250 (coe v0) (coe v1) (coe v2) (coe v3))))))))
-- Once.LinCore.VCode.Passes.Decided._.nil
d_nil_192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  [Integer] -> Bool
d_nil_192 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_nil_192 v5
du_nil_192 :: [Integer] -> Bool
du_nil_192 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.anyN
d_anyN_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  (Integer -> Bool) -> Integer -> Bool
d_anyN_194 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_anyN_194 v5 v6
du_anyN_194 :: (Integer -> Bool) -> Integer -> Bool
du_anyN_194 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v0 v2)
                (coe du_anyN_194 (coe v0) (coe v2)))
-- Once.LinCore.VCode.Passes.Decided._.namedB
d_namedB_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_namedB_202 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_namedB_202 v4 v5
du_namedB_202 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_namedB_202 v0 v1
  = coe
      du_anyN_194
      (coe
         (\ v2 ->
            MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
              (coe
                 MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v1)
                 (coe
                    MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                    (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814 v2)))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_N_64 (coe v0))
-- Once.LinCore.VCode.Passes.Decided._.namedT
d_namedT_204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_namedT_204 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_namedT_204 v4 v5
du_namedT_204 ::
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_namedT_204 v0 v1
  = coe
      du_anyN_194
      (coe
         (\ v2 ->
            MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
              (coe
                 MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v1)
                 (coe
                    MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24
                    (coe MAlonzo.Code.Once.LinCore.Lower.du_tl_826 (coe v2))))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_N_64 (coe v0))
-- Once.LinCore.VCode.Passes.Decided._.allB
d_allB_214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_allB_214 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_allB_214 v5 v6
du_allB_214 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_allB_214 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v2)
             (coe du_allB_214 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.apartB
d_apartB_224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_apartB_224 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_apartB_224 v5
du_apartB_224 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_apartB_224 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe
                du_allB_214
                (coe
                   (\ v3 ->
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                        (coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                           (coe
                              MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v3))))))
                (coe v2))
             (coe du_apartB_224 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.vopP
d_vopP_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_vopP_232 ~v0 ~v1 ~v2 ~v3 ~v4 = du_vopP_232
du_vopP_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_vopP_232
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopP_1830
-- Once.LinCore.VCode.Passes.Decided._.pOK
d_pOK_234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pOK_234 ~v0 ~v1 ~v2 ~v3 ~v4 = du_pOK_234
du_pOK_234 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pOK_234
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_pushOK_1834
-- Once.LinCore.VCode.Passes.Decided._.fw
d_fw_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_fw_236 v0 v1 v2 ~v3 v4 v5 = du_fw_236 v0 v1 v2 v4 v5
du_fw_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_fw_236 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (coe
         du_flag_156
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_validF_2168
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe v1) (coe v2)
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_66 (coe v3))
            (coe v4))
         (coe ("valid" :: Data.Text.Text)))
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_flag_156
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsF_1746
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3))
               (coe v4))
            (coe ("calls" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_156
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_targetsF_1242
                  (coe v4))
               (coe ("targets" :: Data.Text.Text)))
            (coe
               du_flag_156
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cvP_492
                  (coe
                     MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                  (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                  (coe v1) (coe v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_66 (coe v3))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_62 (coe v3))
                  (coe v4))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  ("cover(cv0" :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (coe
                        du_flag_156
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cv'8320'_488
                           (coe v4))
                        (coe ("no" :: Data.Text.Text)))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (" push:" :: Data.Text.Text)
                        (coe
                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                           (coe
                              du_flag_156
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_62 v3
                                 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v4)))
                              (coe ("free" :: Data.Text.Text)))
                           (coe
                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                              (coe
                                 du_flag_156
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bareAt_3070
                                    (coe
                                       MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                       (coe v0))
                                    (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                                    (coe v1) (coe v2)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_66
                                       (coe v3))
                                    (coe v4))
                                 (coe ("bare" :: Data.Text.Text)))
                              (coe
                                 MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                 (coe
                                    du_flag_156
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1954
                                       (coe du_vopP_232) (coe v4))
                                    (coe ("vopP" :: Data.Text.Text)))
                                 (coe
                                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                    (coe
                                       du_flag_156
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1954
                                          (coe
                                             du_pOK_234
                                             (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244
                                                (coe v4)))
                                          (coe v4))
                                       (coe ("pushOK" :: Data.Text.Text)))
                                    (")" :: Data.Text.Text)))))))))))
-- Once.LinCore.VCode.Passes.Decided._.funs
d_funs_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_funs_240 v0 v1 v2 ~v3 v4 v5 v6 = du_funs_240 v0 v1 v2 v4 v5 v6
du_funs_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_funs_240 v0 v1 v2 v3 v4 v5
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
                      (coe du_fw_236 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_flag_156
                            (coe
                               eqInt
                               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v6))
                               (coe (1 :: Integer)))
                            (coe ("retw" :: Data.Text.Text)))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               du_flag_156
                               (coe
                                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                  (coe
                                     du_namedB_202 (coe v3)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v6)))
                                  (coe
                                     du_namedT_204 (coe v3)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244
                                        (coe v6))))
                               (coe ("named" :: Data.Text.Text)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" }" :: Data.Text.Text)
                               (coe
                                  du_funs_240 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe addInt (coe (1 :: Integer)) (coe v4)) (coe v7))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Decided._.prog
d_prog_250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_prog_250 v0 v1 v2 ~v3 v4 = du_prog_250 v0 v1 v2 v4
du_prog_250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.T_Compiled_38 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_prog_250 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      (" prog{" :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            du_flag_156
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_retF_1438
               (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                  (coe v3)))
            (coe ("main-stays" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (coe
               du_flag_156
               (coe
                  du_apartB_224
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                        (coe v3))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3))))
               (coe ("apart" :: Data.Text.Text)))
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  du_flag_156
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_valid_208
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_62 (coe v3))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                        (coe v3))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3)))
                  (coe ("free-ok" :: Data.Text.Text)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (coe
                     du_flag_156
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_heldP_590 (coe v1)
                        (coe v2)
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_66 (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                           (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3158
                           (coe
                              MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                           (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                           (coe v1) (coe v2)
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_H_66 (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_free_62 (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_mainF_58
                              (coe v3))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_VP_60 (coe v3))))
                     (coe ("held" :: Data.Text.Text)))
                  (" }" :: Data.Text.Text)))))
-- Once.LinCore.VCode.Passes.Decided.pushWhyText
d_pushWhyText_262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhyText_262 v0 v1 v2 v3 v4 v5
  = coe
      du_whyOf_166 (coe v0) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled.d_compiled_232
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
